# Lean Wave 10 source preservation

The volumes preserve the literal Lean sources, including draft and
generated certificate shards, without overwriting the Wave 9 archive.
Check the full byte count and SHA256 in PARTS.json after concatenating
each named part in order. Then verify the per-file hashes after
unpacking. For example:

    cat Parts/wave10-short.tar.gz.part* > wave10-short.tar.gz
    sha256sum wave10-short.tar.gz
    tar -xzf wave10-short.tar.gz

CompiledModules classifies individual source modules with a successful
build on this wave's machine. It does not attest a whole case: checked
data and individual numerical shards do not by themselves prove
GridSpan. InputsAndDrafts must not be imported as verified proofs.
See the matched release README for the actual checked theorem scope.
