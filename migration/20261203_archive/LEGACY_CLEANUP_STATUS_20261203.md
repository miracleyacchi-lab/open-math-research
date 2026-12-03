# Legacy cleanup checkpoint — 2026-12-03 JST

## Outcome

- Historical candidates: 19 (13 Friedland, 6 Erdos1052).
- User's earlier successful eligibility check reported exact expected heads and no matching fork/upstream PRs for all 19, at that time only.
- Initial archive failed before a verified bundle was created (Git timeout).
- Local-cache edition stopped at ls-remote timeout (60 seconds).
- Offline archive run using both existing clones: all 19 candidate tip lookups failed with `git cat-file: could not get object info`; ARCHIVE_COMPLETE 0 / 19; NO_REMOTE_CHANGES.
- No branch deletion or ref rewriting was performed by these runs. Do not reuse the earlier eligibility result as permission for deletion.
- Existing manifest: `/home/mirac/legacy-staged-20261203-063517-xw4_d78f/MANIFEST.json` (0 records, local path).
- Do not install additional Lean tooling or repeat these unchanged cleanup commands.

## Connector inspection

- Migration status (`STATUS.md`, blob `157303b5e5930c200af947f2502b22ad63379ac5`) documents 2,818 distinct imported byte sequences, not complete Git history of the 19 candidates; three old Lean originals remain unconfirmed.
- Compare of upstream main to `6466f556f168b080546d45c62e49c53f7dd8992b`: ReadTimeout.
- Exact Git commit API succeeded for the first candidate tip: tree `d55a13c9ee1f34deb6348f6c6b77861d4af198ca`, parent `7f0a12d3d939ee2cb607893a489656a26beced0b`.
- Exact Git commit API succeeded for that parent: tree `ed08bd83d6f2c3a84384f9c0bfe455e32b17f76a`, parent `d6c055107a86385d284067cf0cc65ceae86dc3e5`.
- Exact tip tree API: ReadTimeout. No full branch backup established.

## Protection and next decision

Preserve main, all PR-related refs, ledgers, and all unverified candidates. No repository deletion, history rewrite, or detach. An exact remote metadata read does not establish a restorable backup. Continue normal research and Lean CI in the independent research repository. The legacy fork shares upstream Git objects; removing private branch refs alone cannot guarantee reduced server storage or restored performance. Investigate repository-network performance with GitHub support or upstream maintainers before another broad backup attempt. Resume deletion only with verified archives and fresh ref/PR protection checks.
