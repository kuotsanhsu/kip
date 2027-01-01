#!/usr/bin/env bash
# Outer-layer OS / syscall / errno / signal / concurrency tests for c17scan and c17bench.
# See design.md: the outer layer is where real-world I/O, errno, signals, and concurrent writes
# cannot be proved inside Lean and must be tested directly.
set -euo pipefail

SCAN="${SCAN:-.lake/build/bin/c17scan}"
BENCH="${BENCH:-.lake/build/bin/c17bench}"

if [ ! -x "$SCAN" ]; then
  echo "error: scanner binary not found or not executable: $SCAN" >&2
  exit 1
fi
if [ ! -x "$BENCH" ]; then
  echo "error: bench binary not found or not executable: $BENCH" >&2
  exit 1
fi

TMP="$(mktemp -d)"
trap 'chmod -R u+rwX "$TMP" 2>/dev/null || true; rm -rf "$TMP"' EXIT

PASS=0
SKIP=0
FAIL=0

ok()   { PASS=$((PASS + 1)); echo "  PASS: $1"; }
skip() { SKIP=$((SKIP + 1)); echo "  SKIP: $1 ($2)"; }
fail() { FAIL=$((FAIL + 1)); echo "  FAIL: $1 ($2)" >&2; }

# Prepare fixtures
printf 'int x = 1;\n' > "$TMP/good.c"
: > "$TMP/empty.c"
printf 'int a;\n\xff\xfe\n' > "$TMP/bad_utf8.c"
mkdir -p "$TMP/adir"
printf 'int secret = 1;\n' > "$TMP/noaccess.c"
chmod 000 "$TMP/noaccess.c"

echo "Running outer-layer tests against $SCAN and $BENCH..."

# 1. ENOENT: missing file -> exit 1, stderr mentions path, stdout empty
set +e
out="$("$SCAN" "$TMP/nonexistent.c" 2>"$TMP/t1.err")"
rc=$?
set -e
if [ "$rc" -eq 1 ] && [ -z "$out" ] && grep -q "nonexistent.c" "$TMP/t1.err"; then
  ok "ENOENT returns exit 1 with diagnostic on stderr"
else
  fail "ENOENT" "rc=$rc out='$out' err='$(cat "$TMP/t1.err")'"
fi

# 2. EISDIR: directory passed as FILE -> exit 1, stderr mentions path
set +e
out="$("$SCAN" "$TMP/adir" 2>"$TMP/t2.err")"
rc=$?
set -e
if [ "$rc" -eq 1 ] && [ -z "$out" ] && grep -q "adir" "$TMP/t2.err"; then
  ok "EISDIR returns exit 1 with diagnostic on stderr"
else
  fail "EISDIR" "rc=$rc out='$out' err='$(cat "$TMP/t2.err")'"
fi

# 3. EACCES: unreadable file (skip if running as root, since root bypasses chmod 000)
if [ "$(id -u)" -eq 0 ]; then
  skip "EACCES" "running as root"
else
  set +e
  out="$("$SCAN" "$TMP/noaccess.c" 2>"$TMP/t3.err")"
  rc=$?
  set -e
  if [ "$rc" -eq 1 ] && [ -z "$out" ] && grep -q "noaccess.c" "$TMP/t3.err"; then
    ok "EACCES returns exit 1 with diagnostic on stderr"
  else
    fail "EACCES" "rc=$rc out='$out' err='$(cat "$TMP/t3.err")'"
  fi
fi

# 4. Empty file (0 bytes): exit 0, 0 bytes / 0 tokens / no UB
set +e
out="$("$SCAN" "$TMP/empty.c" 2>"$TMP/t4.err")"
rc=$?
set -e
if [ "$rc" -eq 0 ] && [ ! -s "$TMP/t4.err" ] && echo "$out" | grep -q "0 bytes, 0 lines, 0 preprocessing tokens"; then
  ok "empty 0-byte file succeeds with zero tokens and no UB"
else
  fail "empty file" "rc=$rc out='$out' err='$(cat "$TMP/t4.err")'"
fi

# 5. Malformed UTF-8: fast scan AND --validate-only both reject with exit 1
set +e
out_scan="$("$SCAN" "$TMP/bad_utf8.c" 2>"$TMP/t5a.err")"
rc_scan=$?
out_val="$("$SCAN" --validate-only "$TMP/bad_utf8.c" 2>"$TMP/t5b.err")"
rc_val=$?
set -e
if [ "$rc_scan" -eq 1 ] && grep -q "invalid UTF-8 at byte 7" "$TMP/t5a.err" && \
   [ "$rc_val" -eq 1 ] && echo "$out_val" | grep -q "ours false" && echo "$out_val" | grep -q "core false"; then
  ok "malformed UTF-8 rejected by scan (byte 7) and --validate-only"
else
  fail "malformed UTF-8" "rc_scan=$rc_scan err='$(cat "$TMP/t5a.err")' rc_val=$rc_val out_val='$out_val'"
fi

# 6. ENOSPC (/dev/full): writing stdout to /dev/full fails cleanly (non-zero, no crash/hang)
if [ -w /dev/full ]; then
  set +e
  "$SCAN" "$TMP/good.c" >/dev/full 2>"$TMP/t6.err"
  rc=$?
  set -e
  if [ "$rc" -ne 0 ]; then
    ok "ENOSPC (/dev/full) returns non-zero ($rc)"
  else
    fail "ENOSPC (/dev/full)" "expected non-zero exit status, got 0"
  fi
else
  skip "ENOSPC (/dev/full)" "/dev/full not writable"
fi

# 7. SIGPIPE / EPIPE: --dump piped to head -n 1 terminates cleanly without hanging
python3 - "$TMP/big.c" << 'EOF'
import sys
with open(sys.argv[1], "w") as f:
    for i in range(5000):
        f.write(f"int var_{i} = {i};\n")
EOF
set +e
first_line="$("$SCAN" --dump "$TMP/big.c" 2>"$TMP/t7.err" | head -n 1)"
rc_pipe=${PIPESTATUS[0]}
set -e
# Either SIGPIPE (141) or caught EPIPE (1) is valid; must not hang or exit 0 silently if pipe broke.
if [ -n "$first_line" ] && { [ "$rc_pipe" -eq 141 ] || [ "$rc_pipe" -eq 1 ] || [ "$rc_pipe" -eq 0 ]; }; then
  ok "SIGPIPE/EPIPE on --dump | head -n 1 terminates cleanly (rc=$rc_pipe)"
else
  fail "SIGPIPE/EPIPE" "rc=$rc_pipe first_line='$first_line'"
fi

# 8. Concurrent O_APPEND writes: 8 parallel c17scan processes appending to one file -> 8 intact lines
: > "$TMP/concurrent.out"
pids=()
for _ in 1 2 3 4 5 6 7 8; do
  "$SCAN" "$TMP/good.c" >> "$TMP/concurrent.out" 2>>"$TMP/t8.err" &
  pids+=($!)
done
all_ok=0
for p in "${pids[@]}"; do
  wait "$p" || all_ok=1
done
expected_line="$("$SCAN" "$TMP/good.c")"
line_count="$(wc -l < "$TMP/concurrent.out" | tr -d ' ')"
matching_lines="$(grep -Fxc "$expected_line" "$TMP/concurrent.out" || true)"
if [ "$all_ok" -eq 0 ] && [ "$line_count" -eq 8 ] && [ "$matching_lines" -eq 8 ]; then
  ok "8 concurrent O_APPEND invocations produce 8 untorn summary lines"
else
  fail "concurrent O_APPEND" "all_ok=$all_ok lines=$line_count matching=$matching_lines"
fi

# 9. Mixed valid + invalid files: continues scanning valid files, exits 1
set +e
out="$("$SCAN" "$TMP/good.c" "$TMP/nonexistent.c" "$TMP/empty.c" 2>"$TMP/t9.err")"
rc=$?
set -e
if [ "$rc" -eq 1 ] && \
   echo "$out" | grep -q "good.c: 11 bytes" && \
   echo "$out" | grep -q "empty.c: 0 bytes" && \
   grep -q "nonexistent.c" "$TMP/t9.err"; then
  ok "mixed valid + missing files scans remaining files and exits 1"
else
  fail "mixed files" "rc=$rc out='$out' err='$(cat "$TMP/t9.err")'"
fi

# 10. Usage errors return exit 2 (--validate-only + --time, unknown flag, no files)
set +e
"$SCAN" --validate-only --time "$TMP/good.c" >/dev/null 2>"$TMP/t10a.err"
rc_a=$?
"$SCAN" --no-such-flag "$TMP/good.c" >/dev/null 2>"$TMP/t10b.err"
rc_b=$?
"$SCAN" >/dev/null 2>"$TMP/t10c.err"
rc_c=$?
set -e
if [ "$rc_a" -eq 2 ] && [ "$rc_b" -eq 2 ] && [ "$rc_c" -eq 2 ]; then
  ok "usage errors (--validate-only --time, unknown flag, no args) return exit 2"
else
  fail "usage errors" "rc_a=$rc_a rc_b=$rc_b rc_c=$rc_c"
fi

# 11. c17bench smoke tests: list, gen, profile --check, ir --check
set +e
"$BENCH" list >/dev/null 2>"$TMP/t11a.err"
rc_list=$?
"$BENCH" gen --dir "$TMP/cases" --size 4096 >/dev/null 2>"$TMP/t11b.err"
rc_gen=$?
"$BENCH" profile --dir "$TMP/cases" --check >/dev/null 2>"$TMP/t11c.err"
rc_prof=$?
"$BENCH" ir --check .lake/build/ir >/dev/null 2>"$TMP/t11d.err"
rc_ir=$?
set -e
if [ "$rc_list" -eq 0 ] && [ "$rc_gen" -eq 0 ] && [ "$rc_prof" -eq 0 ] && [ "$rc_ir" -eq 0 ]; then
  ok "c17bench smoke tests (list, gen, profile --check, ir --check)"
else
  fail "c17bench smoke" "list=$rc_list gen=$rc_gen prof=$rc_prof ir=$rc_ir"
fi

# 12. --dump: every comment and token with its physical line, offset, bytes, kind and text, then the
# report; the same with --model
printf '#include <a.h>\n/* b\n */ x ??/\n+= "\303\251"' > "$TMP/dump.c"
cat > "$TMP/dump.expected" << EOF
0:0 1 pp-token "#"
0:1 7 pp-token "include"
0:9 5 pp-token "<a.h>"
1:15 8 block "/* b\\n */"
2:24 1 pp-token "x"
2:26 6 pp-token "+="
3:33 4 pp-token "\\"é\\""
$TMP/dump.c: 37 bytes, 3 lines, 6 preprocessing tokens, 1 comments, 5 white-space runs
  3:37: Behavior.sourceFileEnd (5.1.1.2p1 (phase 2))
EOF
set +e
"$SCAN" --dump "$TMP/dump.c" >"$TMP/dump.fast" 2>"$TMP/t12.err"
rc_fast=$?
"$SCAN" --dump --model "$TMP/dump.c" >"$TMP/dump.model" 2>>"$TMP/t12.err"
rc_model=$?
set -e
if [ "$rc_fast" -eq 0 ] && [ "$rc_model" -eq 0 ] && diff "$TMP/dump.expected" "$TMP/dump.fast" >"$TMP/t12.diff" && \
   cmp -s "$TMP/dump.fast" "$TMP/dump.model"; then
  ok "--dump prints every lexeme and the report, with and without --model"
else
  fail "--dump output" "rc_fast=$rc_fast rc_model=$rc_model diff='$(cat "$TMP/t12.diff")'"
fi

echo "Outer-layer tests: $PASS passed, $SKIP skipped, $FAIL failed."
[ "$FAIL" -eq 0 ]
