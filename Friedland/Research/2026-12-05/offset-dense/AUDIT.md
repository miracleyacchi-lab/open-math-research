# Exact audit (2026-12-05)
Target Arxiv.0805.3777.isGenericRank_of_le_critical; M paper proof, C finite checks, P Lean candidates pending matching CI, original O. Start ledger c13efa0ce9065222f06e0cbf6cb5caf4d2947f78; fixed source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e; previous balanced-multigraph proof 185381d47215f5e3cd170a7ede88ac67ce623b20. Previous exact CI run47447519519 job145440646443 completed success including pinned versions, coverage, build/kernel/axiom audit. Not geometry verification. Relevant prior proof/ledger reviewed, not exhaustive historical independent re-audit.

GF1009/1013 exact modular arithmetic, original and transpose ranks. Local verify.py output:
physical obstruction 1009 3 old 5 new 1 hs 16 offset capacity 4 matrix (130, 72)
physical obstruction 1009 4 old 7 new 1 hs 30 offset capacity 6 matrix (302, 160)
physical obstruction 1009 5 old 9 new 1 hs 48 offset capacity 8 matrix (578, 300)
physical obstruction 1009 6 old 11 new 1 hs 70 offset capacity 10 matrix (982, 504)
physical obstruction 1013 3 old 5 new 1 hs 16 offset capacity 4 matrix (130, 72)
physical obstruction 1013 4 old 7 new 1 hs 30 offset capacity 6 matrix (302, 160)
physical obstruction 1013 5 old 9 new 1 hs 48 offset capacity 8 matrix (578, 300)
physical obstruction 1013 6 old 11 new 1 hs 70 offset capacity 10 matrix (982, 504)
PASS {'offset_exact': 96, 'extremal': 48, 'underbudget': 26, 'degenerate': 96, 'grouped': 72, 'dense': 48, 'dense_positive': 26, 'literal_obstruction': 8}
Local dense_general.py final independent suite:
PASS {'direct': 40, 'positive_nullity': 32, 'two_partial': 12, 'boundary': 25, 'anchor_derivative_blocks': 547, 'direct_grouped': 24, 'explicit_witness': 120}
Initial dense_general.py timed out without output, not counted. Final Numba forward elimination/transpose suite reduced counts, no retries. No floating point rank. Large unrestricted dimensions covered only by mathematical proof, not by extrapolation. Full local archive FRIEDLAND_OFFSET_DENSE_20261205.zip SHA256 a04dce69881426b157e1f869819797848fe135e984afc5724a386053afc951ed, 9 manifest file hashes checked. Local proof SHA256 0d6efdbfa8ff20ad02fdeee67ae86e98db120c38b6190a484ab4389135a2fe57, verify.py 699215a62b03fb9bd08944d59bec78ef010335c7dadd6105cf7c1dd89c5546d9, verify.log 630439232c411c8a9b8d4d5143c6a4dd962450cf396ca2065a5055956e5cecca, dense_general.py 3501b53a213b5945bc44365865dc5fe3389b70cfa1a9517a3f0c07c37f8e4af3, dense_general.log da0f180468198c4e7eab7dd94c1d055922775860c66edea9a8e2d3d2db38c978, Lean exact local git blob d6fee63c1c11f6b0e37a9b76a7369a57f02d1382, SHA256 f38b6052a23fd33ae99ea3694a7b3b8ae9e2b6f7aa8ce32b3e5bae231bc520bb. Full scripts/logs in local archive. Repository compact replay below independently checks the key arithmetic and explicit label-isolation certificates. Local Lean/lake absent. Two linear-map factorization and three arithmetic Lean candidates, no sorry or new axioms. Geometry, dominance, exact ranks, gluing and official checker not formalized. No old repository write.
