# Erdős 1052 — dyadic carry rigidity in two-leaf pure packets

2026-12-02 JST. M = paper proof; C = exact finite verification/regressions; O = open. Original H2 is unchanged and not proved. Start-of-run live retrieval of the shared research index returned HTTP 429, so I did not obtain the latest ledger. Last confirmed ledger in preceding work: blob `712acf203d3d0911fb9752bed7880e770dab355e`; index `9f2b67a992aa5ffe9f874c499fa78db58c0702fc`. The locally preserved selected-vertex, forced-parent, half-unit, and local-packet-charge proofs were consulted. The pinned original target is `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`, upstream parent `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`. No claim of exhaustive literature or concurrent-research novelty while the live ledger is unavailable. No official assignment, submission, lease, beat, or note change.

## 1. Exact setting

Assume the positive exact balance

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1)5^e prod_{p in P}p,

where ordinary primes P are distinct and exclude 2,5. The valuation at every ordinary prime gives unique supply by a source or a larger parent. Children of p are the ordinary prime factors of p+1, with p+1=2^h 5^t prod(children). For a=b*u, b a power of 2, u odd, binary packets are Q_d=Phi_(2bd)(2), d|u. Exact supply gives pairwise disjoint ordinary forests, with Q_d F=2^H 5^W, H=sum h, W=v5(Q_d)+sum t, F=prod(1+1/p)<2. A pure packet means W=0, not merely absence of mixed leaves.

For a nonbase negative packet write c=d/rad(d), M=b*c, y=2^(-M), mu(rad(d))=-1. Assume M is even and M>=6. Mobius inversion gives

    R=Q_d/2^(M*phi(rad(d))) = prod_{j|rad(d)} (1+y^j)^mu(rad(d)/j).

The j=1 factor is (1+y)^(-1). The remaining j are odd >=3, so with S0=y^3/(1-y^2),

    (1-S0)/(1+y) <= R <= 1/((1+y)*(1-S0)).

As y<=1/64, these bounds imply 1/2<R<1 (indeed (1+y)*(1-S0)>1). The exact pure balance and 1<F<2 force H=M*phi(rad(d)) and F=1/R. In particular

    1+y-2*y^3 < F < 1+y+2*y^3 < 1+2*y < 4/3.       (1)

The cubic constants follow directly from S0=y^3/(1-y^2), e.g. (1+y)*S0/(1-S0)<2*y^3. No size bound on rad(d) is used. There is no 3 in this packet, hence every vertex and every ordinary child is 1 mod3. Purity gives odd h at every vertex, and leaves are distinct primes ell=2^h-1 with odd h. By (1) a leaf cannot have h<=M-1; hence h>=M+1.

## 2. A uniform first-order dyadic approximation (new M)

Call a vertex unary-subtree if its complete subtree has exactly one leaf, including the leaf itself. These vertices lie on disjoint bottom segments of upward paths, one per leaf, before any branching. For a leaf ell=2^h-1 and cumulative pure unary exponents B along such a segment, the vertex is

    p=2^(h+B)-C, 1<=C<=2^(B+1)-1,

by expanding the recursion p_next=2^r p-1. Thus 2^(-h-B)<1/p<=2^(-h-B)/(1-y). Let A be the sum of the corresponding dyadic numbers 2^(-(h+B-M)) over all unary-subtree vertices. Within each leaf's segment the positive positions start odd and successive increments are positive odd integers.

The reciprocal sum of all other vertices is at most y^2, **independently of the number of leaves and vertices**. To see this, choose one child per internal vertex, partitioning the forest into upward paths from distinct leaves. The first vertex on any path whose subtree has >=2 leaves is a branching vertex p0 with p0>=2*ell*ell_min-1, where ell is the assigned leaf and ell_min the minimum leaf in the forest. Along the remainder of the path p_next-1>=2(p-1), so the reciprocal sum is at most 2/(p0-1)<=1/(ell*ell_min-1)<=y/ell, since ell_min>=2^M+1. Summing over distinct leaves, with exponents M+1,M+3,... or larger, gives sum 1/ell <= (2y/3)/(1-y/2)<=y. Therefore for S=sum 1/p,

    y*A <= S <= y*A/(1-y)+y^2.                     (2)

Here S<=F-1<2y<1. The elementary product estimate F<=1/(1-S) gives S>=1-1/F. Using (1), S/y >= (1-2*y^2)/(1+y)>=1-y-y^2. Thus

    A >= (1-y)*(1-2*y-y^2) > 1-3*y.

Also A<1. Indeed, if the leaf of exponent M+1 were absent, the geometric sum over disjoint bottom paths would give A<=sum_{c=3,5,...} 2^(1-c)=1/3. The leaf is therefore present. Its reciprocal is larger than its leading term y/2 by at least y^2/4, so A>=1 would give S>=y+y^2/4, contradicting F<=1+y+2*y^3 because y<=1/64. We have proved

    1-3*2^(-M) < A < 1.                          (3)

This strengthens the prior selected-vertex proof, which bounded the error from branching by the total number of vertices times y^2. Here the constant does not depend on the number of vertices or leaves.

As a corollary, if U is the number of unary-subtree vertices, binary carrying gives A<=1-2^(-U) (a sum of U negative powers of 2 strictly below1 has at most U ones after carrying). By (3), U>=M-1. If L is the total leaf count, their distinct odd exponents give H>=U+sum_leaves(h-1)>= (L+1)*M+L*(L-1)-1. For a q-power packet this yields

    (q-2-L)*M >= L*(L-1)-1.

In particular if L>=2 then L<=q-3. This is a structural restriction, not an unconditional upper bound on a.

## 3. A second forced leaf when M=2 mod4 (new M)

Suppose M=2 mod4. The compulsory first leaf 2^(M+1)-1 is 2 mod5. Its unary-subtree path contributes at most 11/14 to A: if the first increment is not1, it is >=3 and the whole contribution is <=1/2+sum_{i>=4}2^-i=5/8; if the first increment is1 then its parent is 3 mod5. From a label 3 mod5, a pure unary increment r odd must be 3 mod4 (an increment 1 mod4 gives a multiple of5), hence >=3, and preserves residue3. The entire contribution is therefore at most 1/2+1/4+sum_{k>=1}2^(-(2+3*k))=11/14. This includes finite paths and paths ending at a branch.

If leaf M+3 were absent, all other leaves would start at positions c>=5 odd, contributing at most sum_{c=5,7,...}2^(1-c)=1/12. Then A<=73/84<1-3/64, contradicting (3). Thus **both 2^(M+1)-1 and 2^(M+3)-1 must be prime leaves**, for arbitrary number of vertices/leaves. This uses no hypothesis that the first leaf has a particular parent. It implies M=1 mod3, since for M>=6 both M+1,M+3 must be prime; M+1 would be composite for M=2 mod3, M+3 composite for M=0 mod3. M=6 is impossible (h2=9), and M=10 is impossible because the required first leaf 2^11-1=2047=23*89. The argument is elementary.

For completeness the second leaf's pure unary parent is also forced when M=2 mod4, M>=10. Indeed M=1 mod3, so the leaf exponent M+5 cannot be prime, and every other leaf starts at c>=7. If the second leaf's path does not have first increment1, its contribution to A is at most 2^-3+sum_{i>=6}2^-i=5/32. With the first path bound 11/14 and all other paths bound sum_{c>=7 odd}2^(1-c)=1/48, we get A<=11/14+5/32+1/48=647/672<1-3/1024, contradicting (3). Therefore 2^(M+4)-3 is a prime parent of 2^(M+3)-1. These extra leaf/parent constraints hold without a leaf-count bound.

## 4. Two-ray no-carry rigidity (new M)

Suppose now that the pure packet has at most two leaves, equivalently A is a sum of at most two bottom path sums. Let m_i count the terms at position i; each m_i is 0,1,2. Each path starts at an odd position and alternates parity. By (3),

    m_i=1 for all 1<=i<=M-3.                     (4)

Proof by first discrepancy. With all previous positions filled once, m_i=2 would make the partial sum >=1. If m_i=0 and m_(i+1)<=1, then even assigning two terms at every later position would give A<=1-2^(-(i+1))<=1-4*y, impossible. Thus m_(i+1)=2 would be required. But the previous singly occupied positions come in pairs: at an odd position both paths that can continue expect odd, and the subsequent even position must be filled by the same path that filled the odd position. This follows inductively starting at position1; a path not yet started also starts odd. Hence if i is odd neither path can next contribute an even position i+1, and if i is even at most one expects the next odd position. In either case m_(i+1)=2 is impossible. This proves (4); a terminated path only reduces the possibilities.

In particular every pair (1,2),(3,4),... through position M-4 belongs entirely to one path. Its two vertices are related by an actual pure unary multiplier2 edge. No assumption that the two paths remain separate at their upper ends is needed; all terms used precede any branching.

## 5. Absolute exclusion of M=2 mod4 with at most two leaves (new M)

Assume M=2 mod4, M>=6 and at most two leaves. M=6 and M=10 were excluded in section 3. For M>=14, the first path has positions1,2, then its label is 3 mod5. As proved above, that path cannot contribute any further complete pair; its remaining pure unary labels stay 3 mod5 and cannot have a multiplier2 step. Thus the second leaf starts at position3 and its path must occupy every position from3 through M-4 consecutively. There are at least M-7 pure multiplier2 edges above this second leaf.

Let D=2^v2(M+2), the two-part of M+2, and choose any prime r dividing 2^D+1. D is a power of 2 with D>=4, so ord_r(2)=2D (2^D=-1 mod r and every divisor of 2D is a power of2). Since (M+2)/D is odd, 2^(M+2)=-1 mod r. The i-th label of a consecutive multiplier2 path above ell=2^(M+3)-1 equals

    p_i=1+2^i*(ell-1)=1+2^(i+1)*(2^(M+2)-1).

At i=2D-2 this is 0 mod r and >r, since ell>2^D+1>=r. Therefore M-7<2D-2, hence M<2D+5. Since M=2 mod4 and D>=4, M<=2D+2.

Write M=2c (c odd), s=v2(c+1), so D=2^(s+1). The inequality implies c<=2^(s+1)+1. If s=1 then c<=5; with c>=3 only c=5 has s=1, and M=10 was excluded. If s>=2, the odd integer (c+1)/2^s is <=2+2/2^s<3, hence equals1. Thus c=2^s-1, and the second leaf exponent M+3=2^(s+1)+1 must be prime. By the factorization of 2^k+1 for k having an odd divisor >1, this forces s+1 to be a power of2, hence a multiple of4 (s+1>=3). Consequently M+2=2^(s+1)=6 mod10 and M+4=8 mod10. The second leaf's first parent is 2^(M+4)-3, which is divisible by11 since 2^8=3 mod11, and is >11. Contradiction.

**Theorem:** every pure negative binary packet with M=2 mod4 and M>=6 has at least three leaves. No bound on the number of vertices, sizes, depth, local/global charges outside this packet, exponent primes, or number of roots. In particular for a=2u, every nonsquarefree negative packet is either charged or has >=3 leaves. This is stronger than excluding only q-power packets j>=3; it eliminates the apparent Mersenne q residual in j=2 as well.

For a=2u, a positive nonsquarefree packet cannot be pure under H2 either. Indeed its normalized R<(1+y)/(1-S0)<64/63 for y<=1/64; sign positive gives F=2/R>63/32>313/160. Exact balance and the fixed five-source base component for 8 not dividing e give F(D5)>=320/313 (the alternatives for e odd and e=2 mod4 are 4/3 and 16/13); hence F(D2)<313/160, contradiction. This positive-packet exclusion is a preceding result, not newly counted. Combining yields the new statement: **if a=2u and d|u is nonsquarefree with W_d=0, its complete forest has at least three leaves.**

## 6. Prime-power corollary; old pure gap (M/C)

For b=2 and j>=2, M=2*q^(j-1)>=6 and the packet is negative. By section 5, a pure such packet cannot have <=2 leaves, including the case q=3 or5. In fact q=3,j>=2 is impossible even without that leaf bound: section 3 would require M+3 prime although M is a multiple of3. For q=5 all q-power packets have v5(Q)=1 by LTE, hence charged. For j=1 and q>=7, M=2 and F=(5/4)/(1+2^(-2q)) under purity. This lies in the old half-charge-one pure-forest forbidden interval [2097152/1678541,2560/2047]. The old finite pure-forest certificate was rechecked (not counted as new). The pure row enumerates all 398 disjoint-leaf packings of ordinary-prime downward closures <=10000. All prefix products below 5/4 have an all-size envelope <=40281426137972736/32355093121484375; the minimum above is 16384/13081. The first is <2097152/1678541 and the second >2560/2047. See the independent implementation in verify.py. The tail uses the chain product bound for parent q>=2p-1 and all odd smooth leaf exponents h, including composite labels; no size cutoff on actual primes. Therefore q>=7,j=1 cannot be pure, independent of leaf count. q=5,j=1 has v5(Q)=1; q=3,j=1 has Q=13 and complete pure tree 13->7 (it is not asserted that an H2 solution exists with that factor). Thus for b=2 a q-power packet with <=2 leaves can be pure only for q^j=3. This conclusion uses a prior computational gap plus the new exact no-carry proof.

## 7. High-dyadic two-leaf consequence (new M; not full exclusion)

Let b>=8 be a power of2, c>=3 odd, M=b*c, with a pure negative packet as in section 1 and at most two leaves. The first leaf exponent is M+1. If no second leaf starts by position 2b-1 in A, (4) forces the first path to consist of consecutive multiplier2 edges through that position. Choose r|2^b+1; as above ord_r2=2b and 2^M=-1 mod r. Its label at edge index 2b-2 is divisible by r and >r. Since M-3>=2b-1, this is impossible. Thus the second leaf starts at odd position c2<=2b-1. In fact c2=1 mod4. Otherwise its initial label is 2 mod5, it supplies the pair (c2,c2+1), and then it cannot supply further pairs. The first path had residue1 mod5 at the previous position c2-1, so its next pair at c2+2,c2+3 uses a jump3 and then jump1, leaving residue3 mod5 as well. Neither can supply the next pair c2+4,c2+5. But M-4>=2b+4>=c2+5 for b>=8,c>=3. Contradiction. Both leaf exponents are therefore 1 mod4, with second leaf exponent M+c2 and 5<=c2<=2b-3, c2=1 mod4. No general exclusion for this remaining class has been shown.

## 8. Limits, sources and reproducibility

The main original H2 (absolute uniform a-bound) remains open. The new results remove arbitrary-depth pure two-leaf nonsquarefree packets when b=2, but do not bound the number of leaves or charges of all actual packets. In particular charged packets with arbitrary multiple branches and the general fixed-X multi-path limit problem remain. The arithmetic of section 5 gives an actual full-range structural contradiction, not a finite exponent sieve or proof that all H2 solutions have this structure. No unconditional a bound or completion percentage is claimed. No Lean/lake executable available here; no new kernel acceptance, no axiom audit. Earlier computations are only rechecked for the stated corollary.

Run `bash RUN.sh` with Python 3.10+ standard library. audit.py and verify.py perform exact rational envelope checks, synthetic pure subtree expansion checks, no-carry controls, independent pure-gap closure packing, and the modular contradictions. Finite tests support checking the paper proof, not replace it. All result counts are taken from executed logs. The old `prior_half` comparison data is preserved separately; the new scripts are self-contained.

Literature: S. W. Graham, "Unitary Perfect Numbers with Squarefree Odd Part", Fibonacci Quarterly 27 (1989), 317–322, https://www.tandfonline.com/doi/abs/10.1080/00150517.1989.12429544 (path bound context; squarefree odd part classification does not apply here). T. Maciejewski, arXiv:2605.20475 (2026), is a relevant bounded-box preprint, not a proof of finiteness; its proposed p-1 closure inference must not be used for the p+1 dependency graph. For q|p-1 odd, p^e+1=2 mod q, rather than 0. See https://erdosproblemaday.com/report/1052 for an independent audit. No theorem from that preprint is assumed. Other sources are the exact original H2, the previous forced-parent, selected-vertex and half-unit local reports. All mathematical arguments used here are explicit elementary proofs.
