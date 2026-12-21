# P38: exact consumer; not an acceptance receipt

Use OfficialD242772AfterP370203.lean SHA
01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2.
Do not regenerate the D2 terminal witness. Use
Continuation-0412/D2/Terminal and corresponding sealed archive. Strict's
prerequisites are exactly OfficialD2AfterG290203 and GF5ShardF42772Grid
plus their transitive imports. P37's original object and declarations must
not be replaced by propositions with new assumptions.

1. Restore accepted D2 witnesses and historical archive members by SHA.
   The consumer input is exact_grid from the original 42772 configuration.
2. Restore only necessary research dependency boundary objects. Verify
   fixed runtime/package revision and original thin Coverage SHA
   1934c9ab8dcd0b4fa7c88afd2a62e5d1e4cef8ecc0598c2abd399ef13410445c.
   Do not select same-named thick or old SIX_ONE artifacts accidentally.
3. Read lean import metadata and run plan_official_imports.py for both roots.
   Specify digest pins for conflicts. A metadata check does not load any
   proof term or establish kernel acceptance. Incomplete surfaces are
   intentionally refused for linking and not used to run the consumer.
4. Use the existing guarded_verify.sh and vetted strict and independent
   lookup surfaces, Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
   -j1 -M3350 -DwarningAsError=true, 22s/17s, same lock, 4450000 KiB floor.
5. Seal the paired consumer and named audit only on success. Re-fetch
   digest-pinned object closures into an empty directory and run the
   final independent check without redoing accepted old arithmetic.

Named check targets are in OfficialD242772AfterP370203.audit-decls.
