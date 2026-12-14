# Erdős #1052 | Integrated research checkpoint, 2026-12-14 JST

**Neither the original finiteness conjecture nor the literal Left to Solve H2 is proved.** These are paper arguments and, where indicated, exact certificates. They are not official submissions or Lean kernel results.

| Research line | Result and exact scope |
| --- | --- |
| [All-component exponent staircase](EXPONENT_STAIRCASE.md) | In any unitary perfect number, a rapidly growing consecutive block forces different later prime bases with geometrically increasing exponents. If the longest exponent staircase has length at most a fixed (D), then (log_2(2n)+8le9cdot2^k(1-2^{-b-1})^{lfloor k/b
floor}) for (k=omega(n)), (b=D+2). Neither (D) nor (k) is proved bounded. |
| [Odd-hub growth](ODD_HUB_GROWTH.md) and [constant 21](ODD_HUB_GROWTH_REFINEMENT.md) | Every odd hub satisfies (N_etale21 Z_eta,1.59^{r_eta}) and (r_eta<Z_etalog_2eta), with a simultaneous dyadic budget. Moving repeated primes and cross-hub cycles are allowed. External charge is not proved bounded. |
| [Paired cyclotomic transfer](PAIRED_CYCLOTOMIC_TRANSFER.md) | For any odd hub, (S_etage	au(u)log_2(N)/(6max(1,omega(u)))), where (u) is the odd part of (N) and (S_eta) includes all foreign transfer. For sole-five, (Xle Clog_5e), (Cge1), implies (	au(operatorname{oddpart}(e))le18Clog_2(18C)). |
| [Even-five packet obstruction](H2_EVEN_PACKETS.md) | For (e=bu), (b=2,4), (3
mid u), a squarefree (d>1mid u) with odd (v_2(operatorname{oddpart}(Phi_{2d}(5^b)-1)+1)) forces two leaves in its packet with no residual-3 exception. Further congruence restrictions on nonsquarefree exceptions are recorded. |
| [Two-leaf 13 branch and combined classification](TWO_LEAF_13_BRANCH.md), [19 branch](TWO_LEAF_19_BRANCH.md) | If there are at most two ordinary leaves and every repeated odd exponent at the 31 explicitly listed bases is 2 mod 4 or 3 mod 6, the only solutions are 6, 60, 90, and 87360. Other bases, the number of repeated primes, and solution size are unrestricted. |

[Prior-work and literature reconciliation](PRIOR_ART.md) distinguishes targeted review from independent reproof. The [same-day two-leaf baseline](GLOBAL_TWO_LEAVES.md) and [single-five growth baseline](H2_GROWTH.md) are included as dependencies and not counted as new work from this pass.

## Reproduction

Run the certificate scripts in this directory with normal Python 3 (without disabling assertions), using only the standard library. The exact certificates justify finite reductions whose hypotheses are stated in the respective papers; other replay scripts are regression tests, not proofs by sampling. See the files and the ledger for the paper/certificate distinction and outstanding conditions.
