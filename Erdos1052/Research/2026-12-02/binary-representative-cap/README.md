# Erdős 1052 — explicit binary representative-count upper bound (2026-12-02 JST)

**Status M/C/P/O:** paper proof of a conditional upper bound; executed exact arithmetic controls; uncompiled elementary Lean candidates; original H2 remains open. The target and all original assumptions are unchanged. In particular, this report does **not** prove that the new controlling parameter is bounded. It combines and makes quantitative the earlier M22/M24 variable-multiplier approach (§15 of the shared ledger) and source-specific rational gaps (§13). It is not a claim of a new proof of these earlier lemmas or of historical priority.

## 1. Exact model and statement

Assume positive integers a,e and a finite set P of distinct primes other than 2,5 satisfying

    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p.

The established exact balance and unique supply give the complete disjoint source forests D2,D5. A vertex p has a downward child for each ordinary prime q|p+1; each such q occurs only once as a child or source root in the entire balance. Every child is strictly smaller than its parent. Write

    h_p=v2(p+1)>=1, t_p=v5(p+1)>=0,
    p+1=2^h_p 5^t_p prod_children q,
    X=v5(2^a+1)+sum_D2 t_p,
    Y=sum_D5 h_p,
    T=5^X/2^Y=(1+2^(-a)) F(D2),
    F(S)=prod_(p in S)(1+1/p),
    2^Y<5^X<2^(Y+1), sum_D2 h_p=a-Y.

In particular X>=1, 2X<=Y<3X. Choose positive integer representatives h1=1 mod4, h3=3 mod4, with no bounds on their values. Define B(h1,h3) as the number of vertices p in D2 which satisfy all of:
- at most one ordinary child (including leaves);
- t_p=0;
- h_p odd and h_p not in {h1,h3}.
Let B be the minimum over all representative choices. This is an integer minimum of a nonempty set; it is attained. The definition deliberately includes exceptional leaves as well as unary vertices; branching vertices need not be counted. Let Q>=1 be an integer.

**Theorem (M).** If X+B<=Q, define L0=Q+3, C0=18Q+60, and

    H_0=2,
    c(H)=H (H+1)^H,
    H_(i+1)=(4L0+3) 2^(3Q) c(H_i)^L0.

Then

    2^a < H_(C0+1),
    a <= A(Q) := floor(log2(H_(18Q+61)-1)).

The latter is a finite, computable integer function, not a practically sized bound. No bound on either representative, either complete forest's total vertex count, leaf count, or e is assumed. No parity restriction on a,e, no external transcendence theorem. It applies in particular under original H2. The condition X+B<=Q is essential to this proof. A uniform Q valid for all original H2 solutions is NOT established.

## 2. Counting leaves and exceptional vertices

Fix a representative choice attaining B. Let L be the number of binary leaves. A mixed leaf (t>0) costs at least one unit of X. Pure leaves have p=2^h-1. A pure even h is possible only for h=2: if h=2k with k>=2, (2^k-1)(2^k+1)>1 factors p. At most two distinct pure leaves have odd h in {h1,h3}, since h uniquely determines p. All other pure leaves contribute to B. Hence

    L<=X+B+3<=L0.

This also covers an empty D2. In a finite forest the number of branching vertices (at least two children) is at most L, from summing outdegrees. At most one p in the entire P can be 2 mod3: every such p supplies the ordinary prime 3, and supply is unique. Thus D2 has at most two vertices which are either 3 or 2 mod3. Mark these vertices and their ordinary parents if present, at most four vertices.

Define A as the union of the following binary vertices: leaves; branches; mixed vertices; the B counted vertices; the at most four just marked. Then

    |A|<=2L+X+B+4<=3Q+10.

Every vertex outside A is unary, pure, and both itself and its unique child are 1 mod3. For such p with child q, p+1=2^h q implies 2^h=2 mod3, so h is odd; it is h1 or h3 because p is not counted by B. Call these vertices good. Every good vertex, being pure and not 5, has residue 1,2,3 mod5. The connected components induced by the good vertices are directed paths. Each has a bottom vertex whose unique child lies in A, since leaves are in A. Different bottom vertices have different children by unique supply. Consequently there are at most |A| good path segments.

## 3. Uniform number of multiplier runs, without bounding representatives

On an upward edge between good vertices the parent is 2^h q-1. Since 2^h1=2 mod5 and 2^h3=3 mod5, the only possible transitions of residues, with label h of the parent, are

    1 --h1--> 1,   1 --h3--> 2,
    2 --h1--> 3,   3 --h3--> 3.

Other transitions lead to residue 0 or 4, which are forbidden for good vertices. Thus any word of internal edge labels lies in the language consisting of subwords of h1* h3 h1 h3*, with empty initial or final portions allowed. At most four constant-label runs, at most three changes. The bottom vertex's own multiplier may differ from the first internal edge, creating at most one additional change. Mark the bottom of each good path and every good vertex whose h differs from the h of its good child. At most five new marks per good path. Include all of A among the critical vertices. The total number of critical vertices is at most

    |A|+5|A| <=18Q+60=C0.

Every noncritical vertex is pure unary, its child is good, and its multiplier equals the child's multiplier. The definition ensures the multiplier is already fixed by a known child at any continuation. This is why an upper bound on h1,h3 is unnecessary.

## 4. Constant-multiplier extension bound

Fix integers U>H>=2. Suppose no critical vertex lies in (H,U]. Every vertex in this interval descends by its unique child until it reaches a vertex b<=H, since the forest is finite and every leaf is critical. All new vertices in the segment have the same multiplier M=2^h as b; in particular M<=b+1<=H+1. The upward labels satisfy p_(j+1)=M p_j-1 and p_0=b. Modulo the prime b, x -> Mx-1 is a permutation (gcd(M,b)=1), hence the orbit starting at 0 returns to 0 after at most b steps. If the prime segment had at least b new vertices, a later p_j>b would be divisible by b, contradicting primality. Thus j<b, and all vertices <=U are at most c(H)=H(H+1)^H. This step is finite and applies to variable representatives without ever guessing their magnitude. No extrapolation of a finite residue search is involved.

## 5. Force a critical vertex from the exact binary transfer gap

For S=D2 intersect [1,U], closure under children and unique ordinary supply give F(S)=2^u5^v/R, where R is the product of the roots of S. There are at most L such roots (choose one distinct descendant leaf for each). The source identity gives F(S)<=F(D2)<T. The numerator of the positive difference T-F(S) over denominator 2^Y R is a positive integer. If no critical vertex in (H,U], the preceding bound gives R<=c(H)^L0. Consequently

    T-F(S) >= 1/(2^Y R) >= 1/[2^(3Q)c(H)^L0].

For the other direction, choose one child at every internal vertex and partition D2 into L upward paths. A parent label is >=2q-1 for any child q. On any such path, starting with the first omitted vertex p0>U, the j-th omitted label minus 1 is >=2^j U (integers p0>=U+1). Hence the sum of reciprocals of omitted vertices is <=2L/U. Since F(D2)<2, the elementary finite product inequality 1-prod(1-z_i)<=sum z_i applied to z_i=1/(p+1) gives

    F(D2)-F(S) <=2 sum_(p>U)1/(p+1) <=4L/U.

If 2^a>=U, also T-F(D2)=2^(-a)F(D2)<2/U. Therefore T-F(S)<=(4L0+2)/U. Take U=(4L0+3)2^(3Q)c(H)^L0. This upper estimate is strictly smaller than the lower estimate. The contradiction forces a critical vertex in (H,U] whenever 2^a>=U. Iterating from H0=2, if 2^a>=H_(C0+1), the C0+1 disjoint intervals each contain a critical vertex, exceeding C0. This proves the displayed upper bound, including D2 empty. The latter case can also be handled immediately by a=Y<3Q.

## 6. Precisely what remains open

Conversely X+B<=X+|D2|<=X+a-Y<=a, using Y>=2X. Therefore, on the exact original H2 class, uniform boundedness of a is equivalent to uniform boundedness of X+B. The new bound supplies a fully explicit sufficient condition, eliminates the need to assume L and all internal exceptions bounded separately in this condition, and permits arbitrarily large representative h1,h3. It does not establish an unconditional Q or absolute A. It is possible in the presently relaxed arithmetic for X or B to grow without limit; no mathematical contradiction for all such sequences has been proved here. Neither the original H2 nor its R2 children are closed. A previous source-specific Matveev bound uses the total binary vertex count N2; the current bound concerns a different parameter and uses elementary arithmetic only. No quantitative ranking between bounds is asserted.

## 7. Actual reproducible checks and provenance

`python audit.py > verification.json` and `python verify.py > independent.json` were run, then both rerun and compared byte-for-byte. Both exit 0. The primary audit uses trial division, complete successor closures, independent marker definitions, direct finite paths and exact Fraction products. 3,243 candidate prime roots, 793 valid root forests, 3,000 disjoint-union controls totaling 20,262 vertices, 20,262 prefix cancellations, 20,117 tail inequalities, 92 critical-free extensions, 96 transition checks and 1,872 finite legal words. The independent verifier uses a smallest-prime-factor sieve, top-to-bottom paths, 5,131 candidate roots, 1,097 valid root trees, 4,388 single-tree controls and 2,000 union controls (36,668 vertices), 273 graph walks, 856 affine orbit checks and 100 arithmetic first-step controls. The three actual exact balances (a,e)=(2,1),(6,1),(18,4) are outside the original H2 e>=41. Other forest tests are not claimed to extend to any full balance; for tail tests only F<=2 was used. Finite regressions test implementations and boundary conditions, not the universal theorem itself.

The pinned exact target and integration verification at 2e097d213e8b7e4447bcde38f84bdfc2da48dc40 were retrieved (target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623, verification blob ee24362a12ed5cbbbe79c43cde056f109b5d0f9b, status FRESH_LEAN_AND_EXACT_CONTROLS_ACCEPTED). Starting shared ledger blob 8263f4208dbd1f68ccf78e36f5e15020323e6096, including previous no-carry theorem and transfer prefix results; §13 and §15 provide earlier gap and multiplier-change techniques. Upstream reduction PR #169273 retrieved open, not merged; no official acceptance. No previous Lean count increment. `command -v lean` and `command -v lake` returned no executable; `Erdos1052RepresentativeCap.lean` is an uncompiled arithmetic candidate only, no kernel or axiom audit. No official submission, lease, beat/note, or change of assignment.
