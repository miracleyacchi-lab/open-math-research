Use the fixed toolchain and check INPUT_SHA256SUMS from the original worktree root (absolute paths in the receipt record that worktree). The verified direct Lean sources and logs are in ../../Verified/ThirdWing. Rejoin the four Git blobs in numeric order:
```sh
cat accepted-wing-a17-objects.tar.gz.part0[0-3] > accepted-wing-a17-objects.tar.gz
sha256sum -c archive.sha256
tar -xzf accepted-wing-a17-objects.tar.gz
```
Verify the individual olean SHA-256 in the accepted unit manifest before restoring them into the Lean import path. Do not rerun the older accepted cut or the archived receipts.
