# Wave 11 Lean preservation

Concatenate each archive's parts in the order listed in PARTS.json,
verify its full byte size and SHA-256, then unpack. Individual byte
hashes are listed in SOURCE_SHA256.json. Retain the separation between
verified modules, inputs/drafts and the recovered historical originals.
A verified individual shard is not a theorem for an entire format.
