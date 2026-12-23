# Checked knowledge store

A record enters this store only with a source and a checker outcome.

- `baseline_failures.jsonl` and `heldout_failures.jsonl` store programs the checker rejected during the unfine-tuned baseline. Those rows are failed approaches. They are not theorems.
- A later verified theorem needs a checker status and a certificate digest. Model text alone cannot create that row.

The store exists so a later investigator can avoid repeating a rejected program. It is not evidence that Level 4 is closed.
