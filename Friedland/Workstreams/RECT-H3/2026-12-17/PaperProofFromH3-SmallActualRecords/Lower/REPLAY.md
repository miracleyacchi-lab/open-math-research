# Readback

Reference files are from 238ea2, path Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/.
- python3 -B count.py: independent integer enumeration, no rank.
- node PK-REPLAY.mjs --verbose: invokes the unchanged modular rank code and selector, but adds the guard returning before solving a system unless it is a pair with p=k. The 136 rank rows and all four digests for this subset are in PK-REPLAY.log. The coverage line describes the scheduled original selectors; it is not evidence that skipped ranks passed.
- node lower34.mjs; compare all five lines to lower34.log: full catalog rank replay, all four shards. Archived lower34.log is fixed-source evidence; only a successful independent byte comparison counts as a fresh complete replay.
