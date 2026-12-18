```lean
-- orElse for runN
fun s n => f.runN s n <|> (sat p).runN s n
```

Clean the mess in `nonOtherRunN_eq`.
