# Verification record — Plücker divisibility

Local execution, 2026-12-03 JST. Not a fresh Lean pass.
- Arithmetic scan: 118624 nonexceptional formats, L>1: 79441, L>=d: 3102, positive grouped bound: 117402, U<L: 86, additional degree-only completions: 6, rounded-down bounds: 21656, degree improvement beyond divisibility: 7251.
- 28043 formats pass conditional previous independence test, including 8700 from basic divisibility. These are not unconditional proofs unless prior independence is known.
- Degree-only examples (a,b,c,r,L,U,V,rounded_bound): (9,52,176,351,117,233,466,117), (10,28,107,210,70,136,277,70), (12,19,86,171,57,113,226,57), (13,35,183,364,91,271,498,182), (15,25,151,300,75,223,410,150), (17,20,139,272,68,198,370,136).
- GF1009 and GF1013: 40 ordinary sampled Jacobians, 26 grouped/perturbed certificates, 12 transfers among them, 26 dense full-rank samples. Independent replay of all 26 stored factor arrays accepted.
- Certificate list, both primes: (3,4,4;r6,U2,L6), (3,4,5;r6,U4,L6), (4,5,6;r10,U6,L10), (4,5,9;r12,U6,L12), (4,6,7;r12,U8,L12), (4,9,10;r18,U14,L18), (4,13,14;r26,U22,L26), (5,5,5;r10,U4,L5), (5,7,8;r16,U7,L8), (5,9,11;r22,U10,L11), (7,7,13;r26,U12,L13), (7,9,18;r36,U17,L18), (8,8,18;r36,U34,L36). Here U means actual corank at witness, not generic corank. All strict U<L.
- Lake unavailable, exit_code=127. No fresh Lean compilation, official checker acceptance, active CI modification, or complete conjecture proof.

Full downloadable ZIP in conversation: FRIEDLAND_PLUCKER_DIVISIBILITY_20261203.zip, SHA256 349999ed74ae8f8a28501b89341a915bea8528f1315bf8cfc0d0711d0c22a747. 13 entries, CRC and SHA manifest verified. Original full manuscript and exact witness arrays, scripts and logs remain in that ZIP; only condensed proof, verification record and arithmetic Lean candidate are saved in this GitHub directory in this commit. Candidate SHA256 7cae240e9a0f6233a280c70b7ae448b9d202831146815bfc40b47594aed67c8a; original candidate Git blob 1b23fbfb63743ab7ba7b90bfe0d38be99fea19be.
