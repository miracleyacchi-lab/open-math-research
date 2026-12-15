# Unrestricted-period transfer peeling and effective binary exponent cap
2026-12-15 JST. Extends odd-template-peeling-20261215. Main result: an explicit bound on X in terms of the template complexity of EITHER complete source forest, with no parity restriction on templates, valid for every single-five UPN (including even a). Intermediate exact-zero forms are allowed and terminate the transfer peeling. Combining this with an affine prime-return length bound and the ascending frontier inequality gives a fully effective a bound using ONLY unrestricted binary template complexity. This is still conditional on bounded complexity, not an absolute all-solution bound, Lean proof or H2 closure.

## 1. Definitions and exact identities
Let n=2^a 5^e prod p be an actual single-five unitary perfect integer, a,e>=1, distinct ordinary odd primes p outside 5. The equation is
    (2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p.
Unique ordinary supply gives two disjoint source forests, row p+1=2^h 5^w prod(children), h>=1,w>=0. Set c=v5(2^a+1), X=c+sum_binary w, Y=sum_five h. Exact valuations give
    a=Y+sum_binary h, e=X+sum_five w,
    2^Y<5^X<2^(Y+1), X>=1.
For full binary/five forest, write root product R_i, smooth row product D_i, normalized root product f_i=R_i/D_i, ordinary abundance 1/f_i. Then
    2^a+1=5^c R_2, 5^e+1=2 R_5,
    5^X 2^(-Y) f_2=1+2^(-a),
    2^(Y+1)5^(-X) f_5=1+5^(-e).                      (1)
Both prefactors on the left are <2. Also 2^(-a)<=2^(-Y)<2*5^(-X), 5^(-e)<=5^(-X).
In the odd-a stratum one can remove isolated root 3 (c=0): then its abundance 4/3, height 2, are removed, and if f is the normalized product of the remaining trees,
    3*5^X 2^(-Y-2) f=1+2^(-a).                       (2)
The modified prefactor is also <2.

A template representation partitions the chosen forest into base rows (including every leaf and branching row) and contiguous unary blocks, each consisting of k>=1 exact repetitions of a list of t>=1 smooth even multipliers. Define K=#base rows+sum t, with arbitrary template lengths t; k, m_i, prime sizes unbounded. Every forest has a representation, e.g. all single rows, but the minimum K is not known bounded globally. Write K2,K5 for the unrestricted minima on the full binary/five forests; K2' for the unrestricted minimum on binary minus 3 when a odd.

## 2. Reciprocal-atom prefixes for arbitrary templates
Use the exact normalized recurrence and atom formula from odd-template-peeling (no protection from its Section 3 is needed here). At a base row with product D and normalized child values f_i, use prod f_i - 1/D. At a repeated block, write D0 for the lower subtree product, M_j=prod_(i<=j)m_i, M=M_t, D1=D0*M^k. The normalized value decreases by
    sum_(j=1..t) M/(D0 M_j (M-1))*(1-M^(-k)).
For j<t the signed subtraction is
    1/(D0 M_j) + 1/(D0 M_j(M-1))
       - 1/(D0 M^(k-1) M_j(M-1)),
and for j=t it is 1/(D0(M-1))-1/(D1(M-1)).
Each base has 1 atom and each block 3t-1 atoms, total N<=3K. Sort all signed reciprocal atoms by increasing denominator d, with negative corrections before positive corrections at ties. Restore the first l atoms, giving root-normalized forest product f_l, f_0=1 and f_N=f.

As proved previously, 0<f_l<=1: local net corrections nonpositive, lower unnormalized values >=2, and all negative corrections at a periodic block have magnitude <=1/D0. The atom change at normalized forest level is <=1/d because products of other normalized children are <=1. Denominators of monomials in the recursive expansion divide the product of selected atom denominators; thus h(f_l)<=S_l=sum_(i<=l)ln d_i. For l<N,
    |f_N-f_l|<=N/d_(l+1).                              (3)
These arguments do not depend on parity of t, on G=prod(M-1) being coprime to 3, or on any bound on G.

## 3. Transfer-normalized peeling: ZERO prefixes now terminate successfully
Write rho f_N=1+epsilon for any of (1),(2), so rho=g 2^b5^v with (g,b,v) respectively (1,-Y,X), (1,Y+1,-X), (3,-Y-2,X). In every case rho<2, 0<epsilon<2*5^(-X) (or <= suffices), |b|,|v|<4X+4. Put Lambda_l=rho f_l-1. For nonzero Lambda_l use Matveev's positive rational product theorem (degree one, <=3 bases 2,5,g f_l). Take C=10^12, L=1+ln(4X+4), V=1+ln g<=3. As h(g f_l)<=ln g+S_l, height parameters 1,2,V+S_l work (trivial bases may be omitted). Indeed 1.4*30^6*3^4.5*2<C. Then
    |Lambda_l|>exp(-CL(V+S_l)).                        (4)
For l<N, (3) implies
    |Lambda_l|<=2*5^(-X)+2N/d_(l+1).                  (5)
The key NEW case: if Lambda_l=0, the partial root product f_l is exactly
    2^Y/5^X, or 5^X/2^(Y+1), or 2^(Y+2)/(3*5^X),
respectively. These fractions are in lowest terms. In every case the denominator is >=5^X (strict > for the second and third). Thus
    X ln 5 <= h(f_l) <= S_l.                           (6)
No attempt to exclude a zero prefix, or to apply Matveev to zero, is required. Crucially the exponent bound in (4) is logarithmic in X, NOT in a or e. This removes the previous obstruction when even templates produce factors of 3 in the auxiliary denominator.

For N>=1, stop at any l satisfying X ln5<=CL(V+S_l)+ln4. All zero prefixes necessarily stop by (6). If not stopped at l<N, use (4),(5) and 2*5^(-X)<(1/2)exp(-CL(V+S_l)) to get
    ln d_(l+1)<ln(4N)+CL(V+S_l).
Set Z=V+ln(4N)+1, z_l=Z+S_l. On continuing, z_(l+1)<=(CL+2) z_l<=3CL z_l. At l=N the final Lambda_N=epsilon>0, with epsilon<=2*5^(-X), so (4) makes stopping compulsory. Hence, using ln5>1 and Z<=8N,
    X < 2Z [3C(4+ln X)]^(N+1).
With r=N+1, t=ln X, the elementary inequality 4+t<=4r exp(t/(4r)) yields X^(3/4)<2Z(12Cr)^r. An intentionally rounded explicit bound is
    X < B(N)=[16N (12*10^12*(N+1))^(N+1)]^2.          (7)
Consequently for any nonempty chosen forest,
    X < B(3K),                                        (8)
with arbitrary template lengths. This improves the previous odd-only binary theorem (even though its former stronger bound on a still applies when all periods are odd). For a full binary empty forest, 2^a+1=5^X. For a=1 impossible, a=2 gives X=1, a>=3 forces X even mod8 and (5^(X/2)-1)(5^(X/2)+1)=2^a. Both factors powers of 2 differing by 2 would be 2 and 4, impossible. Thus the empty case already has a=2,X=1. The five forest is always nonempty. In odd-a actual H2 binary minus3 is nonempty because X>=1 and 3 contributes w=0.

In fact Section 3 only uses (3), rational heights and positivity of a finite prefix approximation with at most N reciprocal errors. It also applies to other representations satisfying those exact bounds. No occurrence of denominator G or coprimality with a fixed prime is used.

## 4. Prime-return for an arbitrary repeated template, sharpened uniform bound
At a nonempty unary block let q be its initial actual ordinary prime (not one of its template rows). Write M>1 for template multiplier product and V0 for its integer translation; one complete copy acts by x -> Mx - V0. From iterating even multipliers >=2 we have 0<V0<=M-1. Thus the first copy top label p satisfies p>=M(q-1)+1. As q does not divide M (smooth, q outside 2,5), this affine map modulo q is invertible.

If M !=1 mod q, its order divides ord_q(M)<=q-1: translating to its fixed point conjugates the map to multiplication by M. If M=1 mod q, the map is a translation with order 1 or q. So in all cases a positive power r<=q is the identity modulo q. If k>=r, the prime after r copies is >q (strict ascending prime labels) and divisible by q, contradiction. Hence
    k<r<=q, in particular k<=q-1.                     (9)
This holds without any rationality, primality assumption on M, denominator bound, or parity restriction. It sharpens the more wasteful return modulus (M-1)q.

If ALL rows of the first template copy have labels <=P (P>=3), then q<=P, M<=P/(q-1)<=P and each label of the ENTIRE block is less than q M^k<=P^(P+1). This remains true even if many rows of other blocks interleave by label, and requires no bound on hidden labels of other blocks.

## 5. Arbitrary binary prefix, with direct source charge c allowed
We extend the former odd-a next-missing-row inequality to general a. Take any downward-closed prefix of the full binary ordinary forest. Let A be its active root product (1 if empty), H,W its sums of h and w (excluding direct source charge c), r its active root count. Let L0=X-W>=0 (at least the total charge of missing rows). If P is the least missing ordinary prime, put
    f=2^H5^W/A, R=5^X/2^Y,
    D=R/f=5^L0 A/2^(Y+H), d=5^L0 A-2^(Y+H).
The exact abundance identity gives D=(1+2^(-a))*F_missing>1; d is a positive integer. Also a>=Y+H+1, so E=1+2^(-Y-H-1) satisfies D>E and 1+2^(-a)<=E.

Partition missing rows into ascending paths, choosing one missing child at each vertex that has any missing child. A path start either uses one of r distinct active prefix roots, or is a smooth leaf 2^h5^w-1 with 0<=w<=L0. Along any path starting p>=P all labels grow by at least q_next>=2q-1, giving product abundance <=1+2/(p-1). Summing 2/(p-1) over all distinct missing smooth leaves by geometric summation over h for each w yields <=4(L0+1)/(P-1). The other starts contribute <=2r/(P-1). (This is the full proof of DEFICIT.md Section 4 with the fixed-root restriction omitted; permitting every active root and all w<=L0 only enlarges the bound.)
With C0=2r+4(L0+1), if P-1>C0, total missing abundance <=1/(1-C0/(P-1)), hence D<=E/(1-C0/(P-1)). If P-1<=C0 the following inequality is automatic. Both cases give
    P <= 1+C0 D/(D-E)
      = 1+2 C0 5^L0 A/(2d-1)
      <= 1+2 C0 5^X A.                                (10)
For odd a and removed 3, always include this actual root in the prefix; then r counts it too, a safe overcount. No upper bound on a or total degree/row count is assumed.

## 6. Explicit effective a bound given unrestricted binary complexity K
Take any representation with K>=1, full binary or (for odd a) binary minus isolated 3. Set U=B(3K) and C0star=2(K+1)+4(U+1), with actual X<U by (8). Define recursively
    P_0=3,
    T_j=P_j^(P_j+1),
    P_(j+1)=1+2 C0star 5^U T_j^(K+1), j=0,...,K-1.   (11)
Mark all base rows and the t rows in the FIRST copy of each repeated block, exactly K marked labels (excluding fixed 3 if removed). Order all actual binary rows by increasing prime labels. We show the j-th marked label is <=P_j by induction. Before the first marked label there can be no ordinary unmarked row except fixed 3 if removed; at step j every nonmarked row before the next marked row belongs to a block whose whole first copy has occurred, hence all such labels <=T_j by (9) and the induction assumption. All already marked labels <=P_j<=T_j. The prefix immediately before the next marked label is downward closed because children are smaller, and has every label <=T_j. Its active roots have disjoint complete subtrees, each containing a distinct leaf; there are at most K+1 leaves (all leaves marked except possible fixed 3). Thus r<=K+1, A<=T_j^(K+1), C0<=C0star. Apply (10) to the next marked row, which is the least missing row for that prefix. This proves (11). Importantly we do NOT assume that one block is completed before moving to another; interleaving is harmless because bounds apply once its first copy has occurred. After all K marked labels, every remaining unmarked label <=T_K by (9).

The final ordinary binary root product is at most T_K^(K+1) and 5^c<=5^U. Therefore
    2^a+1 <= 5^U T_K^(K+1),
    a < 3U+(K+1) ceil(log2 T_K).                      (12)
The prior all-single-five five-frontier bound e<5^X also gives e<5^U. This is a genuine explicit finiteness theorem in each class of bounded unrestricted binary template complexity, for all a>=1. It covers even-length repeated pure or mixed blocks, arbitrary branching, arbitrary individual multipliers, and arbitrary repetition counts. The size of (11) is enormous and no practical search through it is asserted. A fixed cap on five complexity alone bounds X and e but does NOT imply the binary complexity cap used in (11).

## 7. Consequences, remaining gap and validation
Combining (7),(8) for both full forests yields, when both are nonempty,
    X < min(B(3K2), B(3K5))
(and in odd a one may use K2' instead of K2). Existing e<5^X plus (11),(12) now bounds both exponents in every fixed-K2 or fixed-K2' class without any period parity restriction. An X-unbounded sequence necessarily has unrestricted K2 and K5 both diverging at least on the order of ln X/ln ln X, by the same elementary inversion of B as the preceding report. An a-unbounded odd-a family with X fixed must also have K2' unbounded, now with an explicit cap conditional on any specified K2' rather than a limit argument.

No bound on the unrestricted complexity itself, no numerical universal absolute upper bound on X,a,e, no H2 or Erdős 1052 closure, no Lean verification or exhaustive originality audit. The remaining obstacle is to rule out arbitrarily nonperiodic/separated templates (or unbounded leaves/branches), not to bound the repetitions of even-period blocks. The checks below concern exact arithmetic and recurrence; not a finite search extrapolated to arbitrary exponents.

Sources:
- Official H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Previous template atoms and protected version: https://github.com/miracleyacchi-lab/open-math-research/tree/666c6f149a060e4805995c6117de5b0b1d30c3aa/Erdos1052/Reports/odd-template-peeling-20261215
- Previous odd prefix bound (DEFICIT.md): https://github.com/miracleyacchi-lab/open-math-research/blob/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215/DEFICIT.md
- Previous mixed recurrence theorem: https://github.com/miracleyacchi-lab/open-math-research/blob/b43ce33a443d13497d73bfb329304816fea8663c/Erdos1052/Reports/odd-recurrence-scc-20261215/PROOF.md
- Five-frontier e<5^X: local deliver/PROOF.md Section 2 (read and checked).
- Matveev product-form theorem, Bravo-Herrera Theorem 3 (degree-one specialization), https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf , live checked.
