# Erdős 1052 — signed-half all-depth dyadic gap

2026-12-04 JST. M: elementary paper proof; C: exact finite arithmetic controls; O: original H2 remains OPEN. No official submission or change of assignment.

## 1. Scope, inherited premises, and distinction from earlier results

Let positive a,e and a finite set P of distinct ordinary primes (excluding 2,5) satisfy the exact balance
    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p. (E)
Ordinary prime valuations are one on the RHS, so the complete source forests D2,D5 are disjoint and every ordinary child is strictly smaller than its parent. For p put h_p=v2(p+1), w_p=v5(p+1). The original H2 has additional recorded congruences and e>=41, 8 not dividing e; see ../../Research/legacy/phase9/target_H2.txt (blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623).

In odd-e H2, 3 is a five-source root, so D2 is 3-free and every ordinary binary label is 1 mod3. The exponent a is even, else 3 is also a binary root. If 4 divides a, then 5 does not divide 2^a+1, and its entire ordinary prime product would be 1 mod3 although the source is 2 mod3. Thus a=2s with s odd. Write s=2m+1 and
    Q_eps=2^s+eps*2^(m+1)+1, eps in {-1,+1}.
Their product is 2^(2s)+1 and they are coprime. Each Q_eps has its own disjoint complete descendant forest S_eps. Define W_eps=v5(Q_eps)+sum_{p in S_eps} w_p. The earlier transfer-no-carry proof establishes m>=3 and W_+,W_->=1 on original H2 with a=2s (indeed its small-a elimination yields m>=6). That paper's positive-half-budget result is an inherited input, not newly proved or Lean-checked here. Its zero-charge exclusion uses the archived Lean theorem no_unary_uncharged_half. Retrieved the exact source blob cd9a2c6d7deea2813e68b4f448edbfcddf981b19 at ../../Lean/legacy/phase9-378456c/UnaryArithmetic.lean and its archived axiom report ../../Research/legacy/phase9/UnaryArithmetic.check.log (blob e80748255e0f2569da9ccd3bb0eb6ef1cb6bc642, only propext, Classical.choice, Quot.sound). The entire no-carry H2 bridge remains a paper argument, not a fresh Lean build.

The main proof below requires only a signed factor with m>=3, its complete distinct ordinary-prime forest, all its ordinary roots 1 mod4, absence of 3 in the forest, positive total W, and abundance <3/2 when extending the small-h ancestor inequality. These hypotheses hold in odd-e H2: every root divides 2^(2s)+1, so -1 is a square modulo the root and h_root=1; F(D2)<3/2 since 3 is in D5. No bound on s, X, e, root count, forest depth, or M2/M5 is assumed. In particular s=q may be an arbitrarily large prime.

Starting ledger 341e965f2db76956c282943605551dd1d9b091ab. Consulted exact original reports adaptive-alphabet/PROOF.md, all-packet-cut/PROOF.md, global-budget/CROSS_SOURCE.md, near-quadratic/README.md, joint-budgets/EXCEPTIONAL_MULTIPLIERS.md, ANCESTOR_BOUND.md, ARBITRARY_DEPTH_GAP.md, SMALL_ANCESTRAL_GAPS.md, and older anchored-binary-cut, transfer-no-carry, divisor-chain-cap reports. The predecessor all-depth affine determinant estimates are for a whole source lambda^t+1, allowing repeated factors and collisions. This report treats the two actual signed factors separately. The new algebra retains the signed middle power in the determinant, and the exact rounding argument rules out its near-half degeneracy. No priority claim over unreviewed historical or published work. Original public problem https://www.erdosproblems.com/1052 remains open.

## 2. Main theorem

For each p in either signed half of an odd-e H2 balance put h=h_p, d=s-2h. Then
    d>=1,
    s < 2d^2+11d+20.                                      (1)
In addition, if H_anc is the sum of h over its STRICT ordinary ancestors in that same half,
    2h+H_anc <= s+2.                                       (2)
Every other ordinary vertex p' in the same half satisfies
    h_(p') <= 2d+4.                                        (3)
For h>=3, let l count edges from the marked vertex to its ordinary root. The more precise estimate is
    s-h < 6+2d+(d+2)l,     l<=H_anc<=d+2.                  (4)
Thus h < s/2-(sqrt(8s-39)-11)/8 for s>=7. In terms of a=2s, uniformly h<=a/4-sqrt(a)/4+O(1). The explicit inequalities imply an upper bound on a for the subclass containing a vertex with h>=a/4-C: for fixed C>=0, a<16C^2+44C+40. This is not an absolute upper bound on a over all H2.

## 3. Signed rounding: h<=m at EVERY depth

Fix one half Q=Q_eps with S=S_eps and W=W_eps>0. For p in S let U be its upward path including p through the ordinary root. Let H_U=sum_U h_p and F(U)=prod_U(1+1/p). Cancelling the ordinary factors along the path gives
    V=Q F(U)/2^s = 2^(H_U-s) 5^(v5(Q)+sum_U w_p) prod_B r,
where B is the set of remaining source roots and children leaving U. This boundary formula is exact by unique ordinary supply. The odd factor on the right is 3-free. It is >1: if S\U is nonempty there is a boundary ordinary root, and if S=U use W>0. Thus V!=1.

Put z=2^-m<=1/8, f=Q/2^s=1+eps*z+z^2/2, and R=1+eps*z. The upward path has next label >=2p-1. Telescoping gives
    F(U)<=(p+1)/(p-1), hence 0<V-R<=2f/(p-1)+z^2/2.
Indeed f>R, and the path factor bound follows from (1+1/p)*(r+1)/(r-1)<=(p+1)/(p-1) whenever r>=2p-1.

Suppose h>=m+2. Since H_U>=h, V lies on the grid with step 2z (or a coarser integer grid), while R has odd numerator with denominator 2^m. Hence V-R>=z. But p+1>=2^(m+2) implies V-R<=(1+z+z^2/2)z/(2-z)+z^2/2<z, contradiction (divide by z and use z<=1/8).

Suppose h=m+1. If (p+1)/2^h>=3, the same grid with step z and bound V-R<=(1+z+z^2/2)z/(3-z)+z^2/2<z yield a contradiction. Hence p=2^(m+1)-1 is prime. Its exponent m+1 must be prime by the geometric factorization for composite exponents; m>=3 implies m even. Such a p cannot be an ordinary source root (all have h_root=1), so H_U>=m+2. If eps=-1, the step-2z grid and V>1-z force V>=1, and V<=f/(1-z)<1+2z forces V=1, impossible. If eps=+1, V>1+z gives V>=1+2z, and V<=f/(1-z)<1+4z gives V=1+2z. The reduced numerator 2^(m-1)+1 is divisible by 3 since m is even. The boundary formula has 3-free numerator, contradiction. The rational comparisons follow directly for 0<z<=1/8. Thus h<=m and d=s-2h>=1 is odd.

## 4. Signed affine determinant and positivity

Assume h>=3. Choose the path from the ordinary root p_0 to the marked vertex p_l=p. Write
    Q=M_i p_i-B_i, 0<=B_i<M_i,
with M_0=Q/p_0, B_0=0 and step c_i=(p_i+1)/p_(i+1) even >=2. Then M_(i+1)=c_i M_i, B_(i+1)=B_i+M_i. These equations are immediate by substitution and preserve the bounds on B_i. Write M=M_l,B=B_l. Put
    x=2^h, Z=2^d, E=2^((d+1)/2), A=(p+1)/x (odd),
    C=(M+B+1)/x, V0=eps*E+C.
Because h<=m, Q is 1 mod x. Hence C is a positive integer and
    A M= Z x+V0.                                          (5)
Since 0<=B<M, C<=2M/x. Also Q=M p-B>M(p-1) and Q<(3/2)2^s=(3/2)Z x^2. Thus
    A C < 3 Z A x/(A x-2) <=4Z
using A x>=8. In particular A,C<=4Z and |V0|<5Z (E<=Z because d>=1). If V0=0, (5) forces A=1 and M a power of two. The odd initial cofactor M_0 must be 1, all step multipliers are powers of two, the terminal p is a pure Mersenne leaf, and the complete forest of Q is this single pure path; no source-five factor exists. This contradicts W>0. Thus 0<|V0|<Z x. Since A is odd, (5) gives v2(M)=v2(V0)<=d+2. All multipliers even, M_0 odd, and their exact dyadic valuations are the h_p of strict ancestors. This proves l<=H_anc<=d+2 and (2) for h>=3.

The signed determinant is
    Z(B+1)=(A C-Z)M-C V0.
For every prefix, M_i divides M and B is B_i mod M_i. Therefore
    M_i divides Z(B_i+1)+C V0.                            (6)
Crucial positivity even for eps=-1: since E^2=2Z,
    Z+C V0 = Z+C^2-C E = (C-E/2)^2+Z/2>0.
For eps=+1 it is immediate. Thus the RHS of (6) is always positive and at least M_i. This avoids losing the proof when the signed middle term is negative.

## 5. Bounds on cofactors, all other vertices, and total exponent

Write z_i=(B_i+1)/M_i in (0,1]. If M_i>2|C V0|, (6) yields Z(B_i+1)>M_i/2, hence z_i>1/(2Z). The step identity gives c_i=(1+z_i)/z_(i+1). Consequently every step entering M_(i+1)>2|C V0| has c_i<4Z.

From A C<4Z, |V0|<5Z, A<4Z, it follows that A*2|C V0|<40Z^2. If the initial M_0 already exceeds this threshold 2|C V0|, use (6) at i=0: M_0<=Z+C V0, hence A M_0<=A Z+A C|V0|<24Z^2. Otherwise the last M_i below the threshold has A M_i<40Z^2. The sequence M_i is strictly increasing. Whether or not it crosses the threshold, multiplying remaining steps yields
    A M < 40 Z^2 (4Z)^l.
Together with (5), Z x <45 Z^2 (4Z)^l <2^(6+2d+(d+2)l).
Taking binary logarithms gives s-h<6+2d+(d+2)l. Since l<=d+2, s-h<d^2+6d+10 and s=2(s-h)-d<2d^2+11d+20. For h=1,2 the quadratic bound follows immediately from d=s-2h>=s-4. In odd-e E, F(S)<3/2 and Q/2^s<=145/128, so the exact cancellation 2^H 5^W=Q F(S)<2^(s+1) and W>=1 give H<=s-2. This proves (2) also at h=1,2.

For the bound on every OTHER vertex, note M_0<=Z+C V0<21Z^2. Further (6) gives
    c_i <= [Z(B_i+M_i+1)+C V0]/M_i
        <= 2Z+|C V0| <22Z^2.
Any ordinary prime not on the chosen path is either an ordinary divisor of M_0 (other source root), of one of these step multipliers (a sibling child), of A (a child below p), or a smaller descendant of such a divisor. Hence every off-path label is <22Z^2 and its h'<=2d+4. Strict ancestors have h'<=d+2. For h=1,2, (3) is immediate from h'<=m and d>=s-4. This proves (3) in all cases. For two distinct vertices p,p' in the same half, interchanging their roles gives
    4h+h'<=2s+4,  h+4h'<=2s+4,
    h+h'<=(4s+8)/5.
These are concentration restrictions on arbitrary depths, not a prime-index finite sieve.

In particular the uniform quarter-exponent ceiling and square-root loss refine the whole-source a/2-type bound in joint-budgets/ARBITRARY_DEPTH_GAP.md. Neither theorem applies to arbitrary parity by replacing s with a/2 without checking the 3-free and positive half charge premises. No claimed proof of finiteness for s=q prime or for all s. The remaining family can have all individual h much smaller than s/2, arbitrarily many vertices, and unbounded complexity even with fixed X.

## 6. Executed verification and source provenance

Local Python/SymPy 1.14.0: python audit.py > verification.json; repeat to replay.json and cmp verification.json replay.json. Both actual runs matched exactly. 17,629 integer divisor paths of small signed factors, 136,187 affine prefix checks (including prime-path controls), 3,132 nondegenerate affine paths with 22,995 determinant-prefix checks, 1,192 exact rounding inequalities, 1,000 determinant positivity identities, 40,600 integer threshold checks. 56 signed halves for s=7,9,...,61 and both signs: 3 locally admissible positive-charge 3-free distinct ordinary forests, 4 collision rejections, 49 non-3-free rejections, no unresolved factorizations. 10 actual-prime path cuts and 10 other-vertex bound checks on the 3 local forests. These are local admissibility controls, NOT actual H2 solutions. Integer divisor paths may include composite labels and are NOT prime forests. Factorizations used for the small prime controls were checked for exact reconstruction and deterministic primality in the <2^64 range. Tests corroborate identities and constants; the preceding paper proof is universal. No fresh Lean or Lake executable in this environment; no new kernel acceptance, no axiom audit, no official submission. Local audit SHA256 7f75e0ad12065bf54f73d6ed47df2b41c2c92854abcf67c50f6c7c0f01c1ba7b, Git blob 23acccb4d81bc6c61dcd53440ade5051c26dc493. Result SHA256 2259e0f0b4310e96396a14d07302894869da294f10c94e061bb8a4683d69d895, Git blob 3e85511ae5bb1b715403848686e047a7d4f722df.

Literature status: public Erdős #1052 page still marks the question open; the current proof uses only elementary number theory and the precise earlier research inputs. The earlier affine-path determinant was consulted from joint-budgets; Graham's chain-product bound is rederived in Section 3. No new transcendence input or general squarefree-odd-part classification claimed. Next target: use the marked-path cofactor identities for several simultaneously large vertices and actual cross-source exclusions, without assuming a fixed absolute loss from the quarter exponent.
