# Replace all 58 retained literal anchors by the common first-axis packet construction

Scope: 47 literal even formats listed in EvenAnchorIntegration (excluding the reused a=4 results) and the 11 literal odd exceptions in OddFiniteIntegration. Source pin 0e2323817585028f8410938a76c58b8648ea39fd. This is a replacement mathematical witness route for those formats, not a Lean-verified endpoint or official submission. The old literal matrices and all prior evidence remain intact.

Use exactly the first-axis packet theorem proved in ../first-axis-core-packet-unification/PROOF.md (commit 1ea317ccd94692325a57efd60cc707b22ab1b34d). For each (a,m), choose the smallest positive h<m of the same parity as m satisfying the elementary feasibility conditions below. Set q=(m-h)/2, r=ceil(am²/(a+2m-2)), k=r-aq. Fix k mixed marks with distinct coordinate first factors and arbitrary core long vectors. Let d=a(a-2h-2)+4k, N=a h²-k(a+2h-2), n0=h²-k, n1=n0-2(h-1). Require 0<=k<=a, d>0, N>=0, qd>=N, n0>=0 and (k=0 or n1>=0). All 58 formats admit such a choice. Partition the a first-axis slices into packets with the listed marked/unmarked slice counts and assigned template counts; the integer packing search minimizes the maximum number of independent base templates used, with a tie preference for more packets. The same core marks are used in all base templates. Generate mark/pure coefficients with the frozen 32-bit LCG, seed 20261213+10000*a+37*m. No assumption of randomness or genericity in the finite checks.

In the actual local replay, for each slice the kernel of the literal mixed-mark equations has dimension n1 or n0, as appropriate. The local border matrix has full column rank 4a(h+1), the residual core row space has exactly rank d, and each packet's stack of actual residual rows has full column rank. This was checked in Python/NumPy by exact integer modular row operations over F_1009, in batches. All 58 passed their first sampled seed; some batches were interrupted by execution time limits and resumed from completed cases without changing seeds. No failed rank check. The recorded 58 compact profiles are copied from the successful local run and checked for the exact arithmetic budgets and aggregate counts. The provided verify.py reuses the previous equivalent modular replay implementation (the exact copy was not separately executed at publication).

The established packet degeneration with t=0 mask produces the covered-region witness after lifting actual kernel bases and residual row combinations to the localization at 1009. The independently proved universal width-two cyclic cross theorem and common polynomial nonvanishing allow all covered and ordered cross requirements to coexist on a single actual factor tuple over C. Finally use HeadCoreSupport.spans and GenericSquareGrowth.bounded_of_spans with the unchanged rank/grid/quantifier order. The proof applies to every listed (a,m,m); it is not a replacement of geometry by random numerical assertions.

| quantity | actual count |
|---|---:|
| literal even formats | 47 |
| literal odd exceptions | 11 |
| total | 58 |
| heads in the new constructions | 728 |
| base local templates | 253 |
| packet rank checks | 244 |
| ordered cross pairs replaced by one general theorem | 18530 |
| maximum packet column count | 972 |
| failed sampled seeds | 0 |

Combined with the earlier 49 small odd anchors, 107 formats now have compact common head/core routes (the two groups of formats are disjoint). The remaining packet width of 972 is still substantial and a formal proof of the modular pivot checks may be expensive; the new counts are not measured official RAM/runtime savings. In particular (15,26) uses all ten distinct local templates in one packet and has no template-count reduction. No theorem claiming that every old certificate has already been removed from the Lean dependency graph. Next: certify the actual local modular elimination, integrate the general head/core theorem and prune old literal-anchor imports only after verified replacements.