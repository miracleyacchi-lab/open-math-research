# Uniform charged-ancestor footprint truncation (2026-12-07)

Paper mathematics, H2 OPEN. Exact target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 unchanged, saved declaration blob b9ea54b770ec502f2dc5884bfa3e4178546b9985 (source-jacobian-20261207/TARGET_H2.txt). Both e parities, e>=41, all original filters retained. Start ledger c53e880242f6547b60dc07815ce8e0992f35dff8; LEDGER_SOURCE 2af18641bc79b67323f67bc34727402349b5560e; VERIFICATION bcec3ec0a1c0ed584594f683baf2ca583a594cfb; RESEARCH_WORKFLOW 31654a76c02d8d9d5108cc31f32268eb530e61c2. Targeted prior derivative-denominator, source-jacobian, zero-charge-quotient-rigidity (section2), charged-order-quadratic, compactness and charge escape records read; not archive-wide reproof.

## Universal footprint inequality
For any finite genuine complete ordinary prime forest S, with rows p+1=2^h_p 5^w_p prod(children), h>=1,w>=0, distinct labels outside2,5 and unique supply, F(T)=prod_(p in T)(1+1/p). A=all charged vertices (w>0) and their ancestors; M=minimal charged vertices (no proper charged descendant). M is an antichain and its ascending paths cover A. Each v in M has a distinct actual leaf ell_v below it (disjoint subtrees); leaves are 2^h5^w-1. S minus A is a complete pure forest, not necessarily retaining true source roots.

For R=2^m, take the suffix of each M-path starting at its first r>R. Along a path labels obey p_next-1>=2(p-1), so telescoping bounds the suffix product by (r+1)/(r-1)=1/(1-z), z=2/(r+1)<=2/max(R,ell_v-1). Overlaps only increase the product upper bound. Using prod(1-z)>=1-sum z, valid for all finite 0<=z<=1, gives F(A>R)<=1/(1-B_R) whenever B_R<1. There is NO dependence on total charge, number of roots, height, branching or size.

For J>=m, J>=2, L_J={ordinary prime ell=2^h5^w-1<=2^J,h>=1,w>=0}. In shell (2^j,2^(j+1)] a leaf pair has h+2w<=j+1, so count<=floor((j+2)^2/4) and ell-1>=2^j. Summing the geometric polynomial tail gives
B_R=2 sum_(ell in L_J)1/max(R,ell-1)+[(J+2)^2+2(J+2)+3]/2^J.
Any certified excluded leaf can be omitted in finite sum. The infinite tail overestimates all remaining pairs, no primality claim there. B_R->0 by taking J=m and bounding finite sum using pair count. J20 exact trial-prime and independent sieve agree on25 leaves. B_2048<13/1000<1/60; B_4096<3/400.

Use inherited pure-forest cap C*=1180591620717411303424/600933325557896522919<2, zero-charge-quotient-rigidity-20261207/PROOF.md section2 blob1688297e2e37cb7c242ff30cb8b10e3c79ff975f; five envelope values recomputed independently of archived numerical record. Thus F(S)<=C* F(A<=R)/(1-B_R). The truncated A is intrinsic from S<=R since complete descendant labels are smaller.

## Full E application
Exact E implies F(P)=2/((1+2^-a)(1+5^-e)). For a>=10,e>=41, 1-C*/F(P)>1/60 by exact rational inequality. Therefore F(A<=R)>(1-B_R)/(1-1/60). At R2048 at least one minimal charged label <=2048 must exist; at R4096 the lower bound exceeds 1+9/1000. This excludes all escaping sequences in which every charged VERTEX in both sources escapes, independent of X, not sequences with fixed low charges and escaping charged ROOTS. The 40-label finite candidate disjunction is exact local closure/minimal-charge testing, not all possible H2 supports. Odd e: 3 is isolated five-source root, absent from A. Pure union minus3 is three-free, so use cap16/9 and omit leaf3. At R128 bound<1/10<1-(16/9)/F(P), possible low minimal charges19 or79. Earlier stronger mandatory-label results in odd e are not counted new.

Per source use pure caps C2,C5 (C* always, odd e C2=4/3,C5=16/9), T=5^X/2^Y. Exact inequalities
F(A2<=R)>=(1-B_R)T/[C2(1+2^-a)],
F(A5<=R)>=(1-B_R)2/[C5 T(1+5^-e)].
If binary charged labels all escape, limsup T<=C2 as a->infty, by applying at each fixed R then R->infty. At fixed X this excludes binary charge escape for phases above C2, also for unbounded X with such limit; five analogue if e->infty. No proof every escape has these patterns.

## Derivative connection
Previous epsilon_U=sum_v w_v(B_v-1) (B_v=F(path v-to-root)). Since M-paths cover A, log F(A)<=sum_M log B_v<=epsilon_U. Thus epsilon_U(D2)+epsilon_U(D5)>=log(F(P)/C*)>1/60 for a>=10,e>=41; odd-e strengthened >1/10. Direct source charge excluded from derivative. The previous detector identifies denominator of epsilon_U(D2) with product of charged true binary roots; charged-order quadratic theorem reduces uniform H2 to bounding it. Present estimates do NOT bound that denominator: bounded charged vertices may have unbounded ancestors and extra large charged roots. Neither general bounded-X nor general unbounded-X escape excluded, no absolute a/e/X bound or completion percentage increase.

## Verification
Primary exact Python trial division, Fraction and pure-envelope recursion; independent whole-interval prime sieve and scaled upper tail, geometric identity. Both twice byte-identical, 25 leaf labels agree,606 genuine local trees,477 charged,3030 cut checks; three known E outside H2. Initial math.prod positional start bug corrected; successful final runs counted only. No H2 witnesses. Full local manuscript/code/logs and SHA256 in artifact; compact verification record here. Lean elementary candidates only, local Lean/Lake unavailable, main theorem not formalized. Prior StarExtensionArithmetic run47738092901 job146362756576 success including pin/coverage, build/kernel/axioms and verified commit. No old-repo/official submission/role/lease change.
