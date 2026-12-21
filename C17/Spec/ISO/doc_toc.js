/**
 * <doc-toc for="content"> — Zero-dependency reusable Table of Contents Web Component.
 * Scans headings (h2–h6) inside the target container and builds a nested <ol> inside <details><nav>.
 */
class DocToc extends HTMLElement {
  connectedCallback() {
    const targetId = this.getAttribute("for");
    const root = targetId ? document.getElementById(targetId) : document.querySelector("main");
    if (!root) return;

    const headings = root.querySelectorAll("section[id] > :is(h2, h3, h4, h5, h6)");
    if (!headings.length) return;

    const details = document.createElement("details");
    const summary = document.createElement("summary");
    summary.textContent = this.getAttribute("label") || "Table of Contents";
    details.append(summary);

    const nav = document.createElement("nav");
    nav.setAttribute("aria-label", summary.textContent);

    const rootList = document.createElement("ol");
    const stack = [{ level: 1, list: rootList }];

    for (const h of headings) {
      const level = Number(h.tagName[1]);
      const id = h.parentElement.id;
      while (stack.length > 1 && stack[stack.length - 1].level >= level) {
        stack.pop();
      }
      if (level > stack[stack.length - 1].level + 1) {
        // Clamp skipped heading levels gracefully
      }
      const li = document.createElement("li");
      const a = document.createElement("a");
      a.href = `#${id}`;
      a.textContent = h.textContent.trim();
      li.append(a);

      stack[stack.length - 1].list.append(li);

      const childList = document.createElement("ol");
      li.append(childList);
      stack.push({ level, list: childList });
    }

    // Prune empty nested <ol> elements
    for (const ol of rootList.querySelectorAll("ol:empty")) ol.remove();

    nav.append(rootList);
    details.append(nav);
    this.replaceChildren(details);
  }
}

customElements.define("doc-toc", DocToc);