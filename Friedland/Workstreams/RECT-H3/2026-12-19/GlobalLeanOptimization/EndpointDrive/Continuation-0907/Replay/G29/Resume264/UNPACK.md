This is the immutable 10-of-22 acceptance snapshot, not a checked time-264 boundary.
From Replay/G29, run:
```sh
cat 20261221T001453Z-10sealed.tar.gz.part0[0-2] > 20261221T001453Z-10sealed.tar.gz
sha256sum -c Resume264/archive.sha256
tar -xzf 20261221T001453Z-10sealed.tar.gz
```
Use the extracted directory's README and baseline pins for restoration. The full generated inputs are in the archive, not expanded into direct Lean submission sources.

Then verify and extract the separate late delta `20261221T001630Z-01late.tar.gz` using `Resume264/late-archive.sha256`. After restoring the earlier snapshot, apply its `restore-late.py` to preserve the accepted Rows576 module. The resume point is now Rows640; 11/22 modules sealed. At that snapshot the separately measured guard elapsed was 240.603s before acquisition/availability and 126.905s held, including 93.152s strict and 32.848s independent Lean.
