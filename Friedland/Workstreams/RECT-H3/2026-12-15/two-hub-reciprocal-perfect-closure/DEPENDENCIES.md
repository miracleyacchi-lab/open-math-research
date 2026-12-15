# Dependencies and audit scope

Repository: miracleyacchi-lab/open-math-research. Target: strict rectangular Left to Solve H3 (Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3). Original Friedland https://arxiv.org/abs/0805.3777 ; formal statement https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ .

- Prior G56 at 7c1256e579a7e8377cf27efc01a3de3a411b72f1, Friedland/Workstreams/RECT-H3/2026-12-15/rational-chain-repeated-source-repair/PROOF.md §§1–6: true normalized tangent arms, high/low counts, singleton test, transversal and simultaneous-open lift. New proof uses two hubs and different shared-Y and high-label lifting.
- G54 repeated-source-multi-receiver-lanes and G55 common-span obstruction at start 725b58de7e5bac23b3797d17e05f4e1e74f93d98; G56's source records their earlier dependency hashes.
- At 725b58de7e5bac23b3797d17e05f4e1e74f93d98, Friedland/Workstreams/RECT-H3/2026-12-15/whole-third-negative-layer/ARBITRARY_Y_UNSPLIT.md: exact inverse systems and ordinary fiber–Hartogs theorem; new incidence stratification modifies its §2 only. Other gates and §3 retained. Its PROOF.md supplies the already certified (5,63,88), and whole-fifth-negative-layer/PROOF.md supplies (5,132,189). These prior whole-layer witnesses are not rerun in G57.
- Finite verification uses the exact functions extracted from G39 local.py/literal.py (f3e440e359f695e08f073bc35de1f8faf30ff6a4), G41 check.py (2e25994872ab77594d7ecccbfa2937e06242a853), G50 fast_literal.py (recorded in prior trace). field.py is self-contained.
- Start head 725b58de7e5bac23b3797d17e05f4e1e74f93d98, both Friedland/LEDGER.md and Friedland/Workstreams/RECT-H3/PROOF_TRACE.md read. Presave head 6dc08916e75bf69cc7b14299651145c7157af6f1, both reread; preserved parallel G57 uniform-direct-bands-and-gale-kernel-graphs and G56 contact work.

No new Lean/checker or official acceptance; no claim that all earlier proofs have been independently revalidated. No assertion of novelty against every earlier paper or parallel work.
