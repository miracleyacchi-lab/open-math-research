# Executed verification — 2026-12-03
- Both Python implementations and rerun: identical bytes, FULL_TAIL_INTERNAL_ANCHOR_CERTIFICATES_MATCH.
- 61 candidates: 46 impossible complete subtrees, 10 entire classes with a<=9 (individual bounds in PROOF.md), remaining 11,23,29,47,59.
- All ten strict inequalities independently rechecked with JavaScript BigInt in this upload. No floating-point decision.
- Exact full verification.json and independent.json SHA256: 554194779ac2deffcbcd506da437f88442ba4ac785b1d7e9270d315721a10785.
- Prior anchor13 scripts independently replayed: matching output SHA256 ac61d9dbb3ba783467f062f233d8e05667db1d24b8de7cfe1a616ed406b67481.
- Local lean/lake/elan unavailable. The active Lean module contains 13 auxiliary theorem candidates, not the original H2 or the full packing argument. CI result must be confirmed for this commit. Allowed axioms: propext, Classical.choice, Quot.sound.
- Full local research ZIP SHA256: 099cf07e03c52b7e2bbb2a22bdb19ceb8e6f9f6e83e4c90a3b4e3e8fce2c6487.
- Proof SHA256 4f9bc8be45ae302f0e7512ad06f2fdf7183a4b56a3fd15efdd32dd99e8608381; audit.py f9fc9340fa5394d7d1f6f39ce26b6b4e4ef9bfff237495502bf34abccb8f2bb4; verify.py 671670c3db8c2deba478a2f1615e072bcdb11a33e97e1a70e031a405227fb6fc; Lean 3dbf270771a98901d6885601780f30282b6c57b3b47547f19448ec88f9af7eb5.
