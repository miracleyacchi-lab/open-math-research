Latest root: OfficialAfterThirdWingA17Second0925. Uses the already accepted A17 first root from Continuation-0907. Restore exact pins, do not rerun that root. Rebuild on purpose only with regenerate.sh, or restore checked binary objects:
```sh
cat a17second-objects.tar.gz.part0[0-3] > a17second-objects.tar.gz
sha256sum -c archive.sha256
tar -xzf a17second-objects.tar.gz
```
Check the hashes in Verified/ThirdWing/SHA256SUMS.
