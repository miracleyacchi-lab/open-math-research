# RECT-H3: exact full-receiver quotient rank via rank-one rational-pencil classification

2026-12-15 JST. Continue h3_primal_cross/PROOF.md (primal crossing and shared-star theorem), h3_pair_cycle/PROOF.md and h3_critical_lines/PROOF.md. New result: compute the EXACT first-order map into the *whole* receiver quotient, not only the crossing coordinates. Derive an improved universal H3 corank bound, a new infinite rounded family, and shared receiving suffixes with repeated weights. This is NOT unrestricted H3. No finite determinant seeds in these proofs.

## 1. Set-up

Work over C. Let a,b>=4, L=a+b-2, R genuine freely generic radial (rank-one) pairs, L<=R<=ab and E=ab-R>=L. Write W=ann(span(x_i tensor y_i)) and K_i={F in W | F(x_i,-)=F(-,y_i)=0}. Then dim W=E and dim K_i=E-L. For k selected labels, k<=min(a,b), define
    d(k)=[E-kL+k(k-1)]_+.
Their common conormal space has dimension d(k): quotient by k independent directions on each axis; R-k remaining scalar pair evaluations freely generic. For R>ab or E<L the ordinary all-K_i-zero case is separate and trivial whenever z_i span.

Take disjoint sender and receiver owner groups S,T, sizes s,t>=1 with s+t<=min(a,b), and define D_S=intersection_(i in S)K_i and D_T similarly. Fix arbitrary scalar weights lambda_i for i in T, including repeated values or zero. For F in D_S consider its actual transfer into the receiver quotient
    Q_T = (direct_sum_(i in T) W/K_i) / {(H mod K_i)_i : H in W}.
The map is
    A_lambda(F) = [(lambda_i F mod K_i)_i].
The receiver quotient is the actual first-order cokernel at all z_i coincident on that receiver row. Its dimension is tL-E+d(t), even when the crossing forms do not span its dual. The old crossing calculation could detect up to t(t-1) with distinct weights; the missing cokernel dimension is positive when E<tL-t(t-1).

## 2. Main local theorem

Let g range over the multiplicities of distinct values appearing among lambda_i. Put
    B=sum_g g(g-1),
    M=max(0, d(t), max_g d(s+t-g),
              2E-(s+t)L+s(s-1)+B).

**Theorem A (exact weighted full transfer).**
For every parameter meeting §1, the actual generic quotient rank is
    rank A_lambda = d(s)+d(t)-M.                   (A)
This makes no generic-subspace substitution and is exact even with repeated and zero weights. In particular, if all lambda_i are distinct,
    rank A_lambda = min(d(s), tL-E+d(t)).          (B)
Thus in the distinct-weight case the transfer to ONE whole receiver quotient achieves its universal dimension upper bound.

### 2.1. Lift the quotient problem to pairs of bilinear forms

A transfer relation means there exists H in W with H-lambda_i F in K_i for every receiver i. The space of pairs (F,H) satisfying these conditions is P. Projection to F has image ker A_lambda and kernel {0} x D_T. Hence
    rank A_lambda = d(s)+d(t)-dim P.

We may fix the sender and receiver x/y directions simultaneously to distinct matched coordinate vectors (since s+t<=min(a,b)). They are otherwise generic in the common parameter space. Before adding the other N=R-s-t radial evaluations, form an initial vector space P0 of pairs of bilinear forms satisfying:
- F vanishes on sender rows and columns;
- H vanishes on sender diagonal products;
- F vanishes on receiver diagonals;
- H-lambda_i F vanishes on receiver row and column i.

If distinct receiver indices i,j have different weights then consistency of prescribing H at their cross positions forces F(x_i,y_j)=0. For equal weights, the offdiagonal cell is free in F. There are exactly B allowed offdiagonal cells in the receiver t-by-t submatrix, its t diagonals are zero. Outside that submatrix F is arbitrary in its (a-s)x(b-s) rectangle. H is uniquely prescribed on receiver rows and columns and otherwise arbitrary, except its s sender diagonals. Consequently the exact initial dimension is
    dim P0=(a-s)(b-s)-t^2+B+(a-t)(b-t)-s.

Each of the remaining N radial evaluations requires BOTH F(x,y)=0 and H(x,y)=0 at the SAME freely generic pair (x,y). Thus an immediate dimension lower bound at the end is dim P0-2N = 2E-(s+t)L+s(s-1)+B. Also the subspace F=0 has dimension d(t) at the end. For each distinct weight lambda of multiplicity g, the constant-ratio family H=lambda F has dimension d(s+t-g) at the end, since F must vanish on all s sender rows/columns and all receiver rows/columns whose weight is NOT lambda, retaining all genuine original radial equations. This proves dim P>=M.

### 2.2. Classify the first drop of evaluation rank

For a fixed current vector space P_i of pairs after the first i generic radial conditions, evaluate at a freely generic bilinear input:
    ev_(x,y): P_i -> C^2, (F,H) -> (F(x,y),H(x,y)).
Its rank is either 0,1,2. Rank 0 on generic input implies P_i=0, since polynomial evaluation on all pairs separates the coefficients. As long as rank 2, the next radial pair lowers the dimension by exactly two. If rank stays 2 for all N additions, dim P=dim P0-2N and the theorem follows.

Otherwise study the FIRST stage i<N with generic evaluation rank at most one (i.e. there is still at least one radial pair to add). If P_i=0 or dim P_i=1, one more generic evaluation kills P_i, so final dim is zero. If P_i has dimension >=2, generic rank one means the polynomial identity
    F H' - F' H = 0
holds for every two pairs (F,H),(F',H') in P_i. This is an identity as polynomials in the independent coordinate variables x,y, not just at the original radial pairs.

If all first components vanish, final P is the F=0 space (or a subspace of it), bounded by d(t). Otherwise pick a nonzero first component, write the common polynomial ratio H/F in lowest terms using the UFD C[x_1,...,x_a,y_1,...,y_b]. All pairs in P_i have the form
    (F,H)=(P0 Q,P1 Q)
for fixed coprime polynomial numerator/denominator P0,P1 (P0 nonzero), and variable Q in a linear subspace. The case P1=0 is simply constant ratio zero. For nonzero P1, since the original forms are bihomogeneous of bidegree (1,1), their common gcd and quotients can be chosen bihomogeneous (each factor of a bihomogeneous polynomial is bihomogeneous in this graded polynomial domain). P0,P1 have the same bidegree (u,v), 0<=u,v<=1; Q has bidegree (1-u,1-v). This follows either by multigraded factorization, or by comparing lowest/highest degrees independently in x and y. Coprimality and the polynomial identity imply the scalar Q is a polynomial, not merely a rational function. This classifies EVERY nonzero vector of P_i simultaneously.

- (u,v)=(1,1) would force Q constant and dim P_i<=1, already handled.
- (u,v)=(0,0) is a constant ratio H=lambda F. If lambda equals a receiver weight of multiplicity g, then all remaining pairs stay inside that same constant-ratio family, whose final dimension is d(s+t-g). If it is not any receiver weight, then F must annihilate all s+t directions on each side, whose final dimension is d(s+t)<=max_g d(s+t-g). This also handles lambda=0 if it is not a listed weight.
- (u,v)=(1,0) means P0,P1 are independent linear forms on A (otherwise the ratio is constant) and Q is linear on B. A nonzero pair of this type at the END must satisfy *both* bilinear radial equations at all R genuine pairs. For every radial label either Q(y_i)=0 or P0(x_i)=P1(x_i)=0. On the common generic open where any subset of <=a (resp. <=b) x (resp. y) directions is independent, at most a-2 labels can satisfy the second condition and at most b-1 labels the first for a nonzero Q. Thus R<=a+b-3 would be necessary. But R>=L=a+b-2. Contradiction. For (u,v)=(0,1), interchange A,B. This argument is UNIFORM over the possibly adaptive polynomial factors, since the general-position property applies to every hyperplane and every codimension-two subspace. It does not assume independence of a factor chosen after evaluations from those evaluations.

Consequently at the first rank-one phase, the FINAL surviving dimension is at most max(d(t),max_g d(s+t-g)); or zero in the excluded cases. Conditions at all prefix/evaluation ranks can be imposed simultaneously on the generic open: ranks are polynomial minor conditions, and for any fixed prefix on its rank-open chart the maximal achievable next evaluation rank is attained for generic next factors. Equivalently work over algebraically independent coordinates for all labels and then transfer the nonzero minors to C. The rank-one classification above works after arbitrary specialization on that chart, including adaptively determined P0,P1. Together with the rank-two-only alternative and the lower bound in §2.1, dim P=M. This proves (A).

For distinct weights B=0 and every g=1. Then d(s+t-1)<=d(t), because d(k) is nonincreasing on k<=min(a,b) (also follows directly by imposing extra owner conditions). Write D=d(s). If its untruncated value is negative, rank is zero; otherwise expect=D+E-tL. Thus M=max(d(t),D+E-tL), which gives (B). QED.

## 3. Universal nonuniform primal permutation bound

Given c actual third-factor axes, place t_j owners on axis j. As in prior primal crossing proof, initial kernel direct sum D_j. Perturb receiver owners as z_i=e_j+eps lambda_i e_sigma(j) with distinct weights within each group and sigma a fixed-point-free permutation. The derivative in the TRUE receiver quotient is precisely A_lambda for sender sigma(j). Independent receiver cokernel blocks give
    corank <= sum_j [d(t_sigma(j)) - (t_j*L - E + d(t_j))]_+,  (C)
provided t_j+t_sigma(j)<=min(a,b), R>=L and E>=L. This follows from (B), the elementary first-order nonzero-minor lemma, and joint nonempty opens on the same actual factor parameters. It does not demand independent spaces chosen for different rows. No finite-seed result used. Contrast prior all-cross bound with t_j(t_j-1) instead of the potentially larger exact capacity t_jL-E+d(t_j).

### For EVERY strict original H3 parameter

Original 4<=a<=b<c<(a-1)(b-1), n=ceil(abc/(L+c)), E=ab-n, R=m=n. Let k=floor(n/c), r=n-kc, q=c-r, h=E-kL. If h<=0 the preceding primal uniform theorem finishes H3. If h>0 then r>=1, q>=1, 1<=h<L and ch<=rL. Partition actual owners into q small groups (k) and r big (k+1).

Write
    p=k(k-1),
    D=p+h, B=[k(k+1)-(L-h)]_+,
    Q=max(k(k+1), L-h).
The sender demands are D for small, B for big; receiver capacities are p for small and Q for big. Pair as many small-to-big and big-to-small as possible, x=min(q,r) matches in EACH direction, and pair remaining majority type among itself. A fixed-point-free permutation realizing these type counts exists. If majority has a singleton remainder, choose different leftover source/receiver indices within that type (it has size>=2 and at least one cross-type match); or make one long cycle visiting both types with x alternating runs and remainder majority positions consecutive. Either yields desired type transitions without fixed points.

All source/receiver types used satisfy the radial dimension condition:
By earlier uniform proof n/c<a/2. So 2k+1<=a. If r>q, n/c>k+1/2 then 2k+2<=a as well, permitting big-big pairs. If r<=q no big-big pairs needed. Also R=n>=L: since c>=b+1 and (b+1)(ab-L)>=L^2 for 4<=a<=b, the inequality c(ab-L)>=L^2 gives abc/(L+c)>=L. Prove the displayed inequality by viewing left minus right as a concave quadratic in a; at a=4 it equals 2b^2-3b-6>=0, at a=b it equals (b-4)(b^2-b+4)+14>=0.

Apply (C):
    corank(H3) <= (q-x)h + x[D-Q]_+ + x[B-p]_+.       (D)
This is an explicit unconditional bound for EVERY remaining original H3 parameter, not just for a selected finite range, whether rounded or perfect. One can take its minimum with c h, prior pair/triangle/star bounds and alternative valid axis orientations. It is not necessarily zero. For distinct weights, Q>=cross-coordinate capacity, so (D) cannot worsen an optimized one-to-one balanced crossing permutation; the max cross-type matches is optimal because mapping the larger D to larger Q and smaller B to smaller p minimizes sum of positive differences (D>=B and Q>=p). The prefix bound c h is not a sharp theorem of equality and (D) often improves it substantially.

In particular, if r>=q and h<=L-2k, and either h<=2k OR 2h<=L-k(k-1), then both bracket terms vanish, proving exact H3. The second alternative uses the non-cross cokernel rather than pretending each receiver has generic independent scalar cross tests.

## 4. Infinite rounded H3 family with non-cross recovery

Take arbitrary even a,b with 6<=a<=b, ab==4 mod 5, and put
    L=a+b-2, c=(2ab-5L+2)/5, n=5c/2.
In addition require b<c<(a-1)(b-1); this is automatic for arbitrarily large a,b on this congruence lattice, e.g. a=b=10u+2, u>=1; also a=6,b=10u+4,u>=1. These inequalities are elementary; the latter explicit pair of families can be checked by expanding. c is a positive even integer. Then
    E=ab-n=5L/2-1,
    n(L+c)-abc=c.
Since 0<c<L+c, n is EXACTLY ceil(abc/(L+c)), with a nonzero rounding slack. k=2, r=q=c/2, h=L/2-1. Thus p=2, D=L/2+1, B=[5-L/2]_+=0 because L>=10, Q=L/2+1. (D) is zero. Equivalently, each group of two owners has D=L/2+1 free conormals (large compared with the six crossings of receiver size three); each size-three receiver has that EXACT full quotient capacity, even though its initial own kernel is zero. Match every small sender to one large receiver and every large sender to one small receiver. Theorem A gives all required rank.

This is a proof for an infinite rounded family with genuinely nonintegral n/c=2.5, including a,b both unbounded. For a=6,b=14,c=16, n=40: E=44, L=18, each size-two source demand D=10 and each size-three receiver capacity Q=10, while cross-only receiver gives just 6. This is not a claim of global novelty relative to all old methods. The new proof specifically fills receiver coordinates left over by all-cross transfer.

## 5. Shared full-receiver suffixes for arbitrary mixed profiles

Allow multiple distinct senders on a receiver, with each sender used in at most ONE receiver chunk over the entire construction. Fix ordered chunks of owners of a receiver j. Each chunk r is assigned one distinct sender s_r (not j). Perturb owners in the chunk by nonzero pairwise distinct weights to that sender. Remaining owners unassigned (weights zero). For a given chunk, use the receiver quotient restricted to the SUFFIX of all owners in this receiver starting with its chunk, including all later chunks/unassigned labels. Any functional on this quotient annihilates the original common restriction image, so is also a true functional on the whole cokernel after extension by zero on earlier owners.

For the current sender s_r, the suffix transfer weights are nonzero distinct on its chunk and zero elsewhere in the suffix. Theorem A computes the exact diagonal quotient rank pi(s_r,t_suffix,weights) for that sender. No earlier sender occurs in these suffix rows, because their assigned owners have been dropped from the suffix. Later sender columns may contribute. Therefore order row blocks by chunk order (extend the disjoint sender orders globally) and choose independent quotient functionals for the diagonal block, giving an upper triangular block minor, exactly as in previous shared-star theorem but with the full quotient ranks (A). Distinct receivers have disjoint sender lists, by assumption, so all partial orders have a common global extension. Senders without chunks contribute their initial unreduced dimensions. This proves
    corank <= sum_j d(t_j) - sum_assigned_chunks pi.  (E)
This new sufficient theorem permits multiple senders sharing a full receiver with some repeated zero weights and arbitrary chunk sizes. Radial condition s+t_suffix<=min(a,b) for each diagonal block, plus R>=L,E>=L as above. It does NOT add ranks for multiple chunks of the same sender; that would require joint independence on a common D_S, not merely individual local ranks. Could combine with earlier star allocation by choosing different constructions and taking best bound, not by silently adding ranks.

Example mixed profile a=b=4,R=8,E=8,L=6, third dimension 3, participating owner groups [1,1,3], two nonparticipating? R=8,m=5 leaves THREE ordinary radial labels. Initial kernel dims [2,2,0]. Send first owner of size-three receiver to sender 0, second owner to sender 1; third unchanged. The suffix weights (1,0,0) and (1,0) give rank 2 each by (A). Thus all remaining kernel killed by two senders sharing the one receiver. One-to-one permutation cannot succeed, since the two size-one receivers have zero quotient capacity and both senders require positive corrections. This is an example where sharing is algebraically substantive.

## 6. Validation and limits

Prior files read relevant sections: h3_primal_cross, h3_pair_cycle, h3_critical_lines (ghost comparison), plus earlier row-Gale/three-arm/pole-transfer files. Source original Friedland arXiv:0805.3777; Abo--Ottaviani--Peterson arXiv:math/0607191. The official residual H3.R1.H2 URL did not resolve this turn; last confirmed official state in previous turns R1.H1 proved, H2 open. No new official status asserted. This research uses the stronger original H3 target. Literature and project archive not exhaustively audited for novelty.

check.py computes actual W, K_i, D_S, receiver quotient augmented matrix ranks over GF(1009) for 240 random mixed controls with distinct and repeated/zero weights; all agree with (A), including 15 above the full-cross upper bound. Finite checks are supplements, not substitute for symbolic proof over C. In the broader 4<=a<=32,a<=b<=60,b<c<=400,c<P census (354095 strict triples), census.log audits the improved universal (D) among 344090 cases not handled by prefix sufficient condition alone: improved versus prefix bound 344090; improved versus best balanced one-to-one crossing-only permutation 240217; full gate 2531 (2530 beyond same crossing-only architecture). These are NOT counts of previously unsolved problems or new formats after all earlier proof methods. Initial census in verification.log excludes cases 2(k+1)>a; census.log supersedes it because the optimized permutation only uses big-big when allowed automatically. One actual rounded family control and 10000 arithmetic members of unbounded rounded family tested. shared_checks.py verifies 5 sample shared receiver cases and 36 further ordered suffix checks via genuine factor matrices.

No Lean verification, no upstream submission. General completion still needs simultaneous contributions of a single sender to several receiving suffixes and/or denser sending coefficient patterns. A nonzero bound in (D) is not a counterexample to Friedland. The case (40,54,68) is already handled by the old shared-star theorem but (D) remains positive (680), illustrating that the newer method should complement rather than replace old methods.

## 7. Explicit simplified bound and additional finite checks

For the original remaining sector h>0, formula (D) can be written without d(·):
    corank <= [c-2r]_+ h + min(r,c-r) *
      ( [min(h-2k, 2h+k(k-1)-L)]_+ + [h+2k-L]_+ ).
Here [c-2r]_+=max(c-2r,0). This follows by expanding D-Q and B-p. Both brackets are <=h, and the first is strictly <h, since k>=1 and h>0. Thus this bound is STRICTLY smaller than c h whenever h>0 (r>0 and q>0 guarantee x>0; q+x<=c). It need not vanish. Theorem C from prior primal proof can also give stronger ghost support by applying this universal matching bound to added nonparticipating radial conditions whenever it gives zero; this is legitimate because the theorem (C) on full receivers uses genuine radial factors and only relies on R>=L, E>=L and actual group sizes, not on original ceiling arithmetic. To be precise: for any ghost subset of size ell, use R'=ab-L-ell, E'=L+ell, original m=n and y=c. If the resultant bound (C) vanishes, all such subsets yield directness of their U_j by the earlier ghost identity and joint nonempty opens. This only certifies those ell meeting the bound, not arbitrary subsets at every ell.

original_checks.py adds ten actual full nonuniform permutation controls, each outside the uniform prefix and the balanced one-to-one cross-only gate. All succeed (including k=2 at (7,9,12)). Some small examples may have been established using earlier separate techniques. This brings executed test groups to 240 local ranks, 41 shared suffix controls, 11 literal original full permutation/rounded controls, and 10000 exact rounded arithmetic checks.

The proof is paper-level. A complete general H3 proof still requires rank of dependent multi-source/multi-receiver quotient arrangements with repeated shared sender spaces, especially when neither the new formula nor previous shared-star routing suffices. No claim that the new bound solves all parameters.
