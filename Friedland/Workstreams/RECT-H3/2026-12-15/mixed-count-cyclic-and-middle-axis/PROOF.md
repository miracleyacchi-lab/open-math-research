# RECT-H3 G38 — Unequal two-plane groups and use of the middle even axis

2026-12-15 JST. This work uses the actual divided-difference geometry and polynomial-bin interpolation of the fixed cyclic-even and EVEN_FOUR manuscripts, and the G37 deficit-1/2 proof. The common ledger already closes all canonical positive budgets, four rows, and the equal-size even short-axis cases. This is a new conditional general theorem, not a full H3 proof.

## 0. Setting and notation (first two axes need not be sorted)

Let dimensions be (A,B,C) with A=2s>=6, B>=4, C>L=A+B-2, C<(A-1)(B-1). The final shape is sorted if necessary by exchanging A and B. Set r=ceil(ABC/(L+C)). A and B are interchangeable in the original tensor statement, but in the construction A is the axis split into two-planes; no assumption A<=B is made.

Write r=sm+q, 1<=q<s, and define

    delta=2BC-m(L+C), D=m-B, k=2B-m, ell=C-m.

## 1. G38A: mixed counts, one directed donor per receiver

Assume

    2q>=s,
    D>=0, ell>=2, D+4<=k,
    r-C>=floor((k-1)/2),
    delta<=2q+B+2D+1,
    delta<=2q+k+ell-3.                                      (A)

Then H3 holds with exactly r actual rank-one labels.

### 1.1. Actual row model

Split A into s two-dimensional planes, place m labels in s-q low planes and m+1 labels in q high planes. Denote a group's count by M_g; put K_g=2B-M_g and L_g=C-M_g, D_g=M_g-B, d_g=D_g+2. The displayed gates imply M_g>=B, M_g<C, K_g<=B, and d_h<=K_g for every target/donor pair. For each group choose independently generic pairs of first and middle factors, distinct finite first slopes, and independent third factors within its own group. The order-zero conormal on g takes values in the annihilator K_g-dimensional quotient and vanishes on the span of g's M_g third factors. This is exactly EVEN_FOUR §1: the source middle matrix spans B, so the subtractions of two actual B/C-arm rows force zero at every own third factor. It works group by group without equal sizes.

Every label outside g has two ordinary A-arm rows on g's quotient. Any group h may perturb its first factors toward a different group g; the D_h actual divided-difference rows per label then test g only if no other recipient is used by h. They are zero-at-order-zero combinations of literal tangent rows, and the completed diagonal is a multiple of an ordinary A-arm. No derivative row from a fictitious group or an arbitrary scalar budget is used.

Order groups in one directed cycle: alternate low and high until all low groups are exhausted, then append remaining high groups. Since q>=s-q>=1, every low receiver has a high predecessor. Each source perturbs toward its successor only. Each target g now has exactly one chosen donor h, with D_h derivative rows and 2 ordinary rows per donor label. All other exterior labels are free ordinary pairs for this target.

### 1.2. Unequal partial rank lemma

Suppose a single source has M_h=B+D_h labels, target quotient dimension K=K_g, target third quotient length l=L_g. Assume D_h>=0, 2<=d=D_h+2<=K, and B>=K+D_h-1. Then the M_h*d actual tests from that source attain rank min(M_h*d,K*l) on the K*l entries of the target map.

If D_h=0, its B middle vectors may be an independent basis. At each label both ordinary projected covectors can be assigned freely by the two quotient maps. Assign the 2B rows to consecutive coordinate covectors cyclically modulo K, two distinct ones per label. Each coordinate receives either floor(2B/K) or ceil(2B/K) rows on distinct labels. With the projected third factors in general linear position, these rows attain exactly min(2B,K*l). This case needs no derivative rows or polynomial-bin hypothesis.

The only change from the equal-size partial-rank lemma is that the retained exponent budget B can be one below K+D_h.

If l>=M_h, take independently projected third vectors and use the source monic markers with D_h blocks of one retained exponent plus a marker and an initial block of B-D_h>=K-1>=2. Under the quadratic first-factor perturbation toward the target, completed derivative rows are images of distinct predecessor-coordinate vectors. Choose their first-component quotient images in D_h independent directions and the two ordinary images of the constant coordinate in two further directions. At every label the d vector tests are independent. This proves the required rank in this case.

If l<M_h, use the polynomial-bin construction of EVEN_FOUR §§2–3 and cyclic-even §2, with K columns of length l and d scalar bins. In the overfull case use m'=ceil(K*l/d)<=M_h indices; m'>=l since K>=d. For the underfull case m'=M_h and take exactly d complete bins, leaving the uncovered tail. The two possibilities are:
* Balanced whole-column bins: write m'=u*l+v, 0<=v<l. If v=0 (or in the overfull case u>=ceil(K/d)), use whole-column bins of widths <=u, positive in the overfull case since K>=d. In the underfull v=0 case each of the d bins has width u and the tail is untouched. Thus the sum of occupied widths is <=K.
* Cut bins (v>0): take consecutive bins of length m', with a possible shorter last bin in the overfull case, or a remaining tail in the underfull case. The number of nonempty bins is <=d and their widths sum to at most K+d-1. Every complete bin has width >=2. There are at least two complete bins: in the underfull case all d are complete, and in the overfull case floor(K*l/ceil(K*l/d))>=2 because K*l>=d>=3 and ceil(x/3)<=floor(x/2) for integers x>=3.

Reserve two nonempty bins as ordinary rows; in the cut case reserve two complete bins. Call their widths n_*,n_**. Order all derivative bins by decreasing width n_j, appending empty bins if needed. In the balanced case the initial retained block size
    e=B-sum_j n_j >= n_*+n_**+D_h-1 >= max(n_*,n_**).
In the cut case
    e>= n_*+n_**-2 >= max(n_*,n_**)
since both reserved widths are >=2. These estimates are the required one-retained-position saving. Arrange e initial positions and D_h blocks with n_j retained exponents followed by one omitted marker (empty derivative bins have zero retained exponents and are not tested). The total positions are exactly B+D_h=M_h. If there is no active derivative bin, simply use the ordinary initial block. Otherwise use the largest derivative width first, the exact monic extraction identity and the single-power first-factor perturbation of EVEN_FOUR §2. Assign independent quotient images to the initial block for the two ordinary polynomials and successively scaled images to the derivative blocks. After the ordered row normalization, each bin polynomial has independently assignable coefficients as in the original proof; the initial block is untouched by the marker rows since the largest active width comes first. Empty terminal markers are unused, not needed as extra rows. There are no extra full-recipient markers here.

The polynomial matrix with weighted cyclic shift v has determinant degree m', with simple nonzero roots. Use these roots for the m' used labels and arbitrary distinct roots outside this set for the other M_h-m' labels; the marker identities are for all M_h labels. The left-null-vector evaluations and divisibility argument of EVEN_FOUR §3 give full rank in the overfull case. In the underfull case the same endpoint transport through the d complete bins implies that every kernel vector is determined by the untested tail, with exactly the remaining coordinate support at the boundary column (cyclic-even §2). Hence the kernel dimension is at most K*l-M_h*d, which is also the dimension lower bound. In the balanced underfull case the assertion follows separately for each whole-column bin. This proves the lemma. All coefficient choices are specializations of actual source perturbation/middle parameters and target quotient maps; the quotient openness from EVEN_FOUR applies if M_g>B and K<B. If M_g=B and K=B, generic square pencil quotient maps P1,P2 have P1 invertible and P2 P1^{-1} with distinct eigenvalues. Its kernel in the two-plane tensor B has a rank-one basis from the B distinct pencil roots and their eigenvectors (all roots may be finite by a generic basis choice). Thus free generic quotient maps are realized by B own labels, with independent middle factors. This proves the requisite open realization in the equality case too. Nonzero normalized minors persist for actual parameters. The argument uses the interpolation rank lemma, not the original theorem's critical-rank conclusion.

For the present two sizes, B-(K_g+D_h)=M_g-M_h lies in {-1,0,1}, exactly the range proved above.

### 1.3. Add the free ordinary pairs

At target g, after using its donor h there remain N_g=r-M_g-M_h exterior labels. If the donor tests do not already kill the map, the remaining dimension is K_g L_g-M_h d_h. We need it <=2N_g. Equivalently

    S(g,h)=2(r-M_g)+M_h D_h-K_g L_g >=0.

For low receiver/high donor, direct expansion gives
    S_L=-delta+2q+B+2D+1.
For high receiver/low donor,
    S_H=-delta+2q+k+ell-3.
For high receiver/high donor the surplus exceeds S_H by B+2D+1. There is no low-low edge. Thus (A) gives the dimension bound for every target.

For a freely generic extra pair the ordinary two rows lower the current dimension by two whenever some evaluation image is at least two-dimensional; if dimension one they kill it. The proof is the generic pencil argument in cyclic-even §3: when K_g<B every projective combination of the two quotient maps is surjective. When K_g=B the preceding generic square pencil has P1 invertible and every nonzero projective combination has corank at most one. On a two-dimensional evaluation image the first quotient map is surjective onto its dual (P1 itself surjective), and the two induced maps cannot be proportional: a proportional pair there would force the corresponding pencil combination to annihilate a two-dimensional subspace of K_g, i.e. have corank >=2. A pointwise proportional pair of linear maps with one surjective is proportional, giving the required contradiction in both cases. If a residual space of dimension >=2 has all evaluations of image dimension <=1, its maps have a common one-dimensional image (the linear-map argument in the same section and G37). Once this happens all later surviving maps are rank-one.

No nonzero rank-one map theta otimes alpha can survive all the ordinary exterior tests: among all r-M_g exterior labels any ceil(K_g/2) ordinary pairs span K_g* on a nonempty generic open (the corresponding middle vectors are independent since ceil(K_g/2)<=B, and the quotient matrices are free). Hence at most floor((K_g-1)/2) labels can have both covectors annihilate theta. The projected third vectors are in general linear position on length L_g. Because r-C >= floor((k-1)/2)>=floor((K_g-1)/2), at least L_g of them would have to annihilate alpha, which is impossible. These open conditions are compatible with the donor rank test; the N_g remaining exterior pairs are not used in that test, and may be taken sequentially generically. Thus either ordinary pairs remove two dimensions until zero, or the space reaches a common-line stratum, then the final rank-one exclusion forces zero. This establishes full target rank.

Each target rank condition is a nonempty open of the same actual parameters with the fixed directed cycle. The group h has only one target; specializing each target test independently proves its nonzero minor, and finite intersection in the irreducible parameter family gives simultaneous target vanishing. The first-order actual-row criterion and maximal-minor integer grid bridge of EVEN_FOUR give full H3. This is a proof of (A), not a claim that all remainders satisfy (A).

## 2. Infinite negative families with unbounded delta

For arbitrary integers s>=3, p>=0, choose B=b >= s(2p+1)(4s+2p-3)+1. Set

    a=2s, L=b+2s-2, c=L+2p+1,
    m=b+p, T=4s+2p-3, delta=b-pT.

These are strict admissible dimensions with c>L. Direct calculation gives 2bc-m(L+c)=delta>0 and

    q=ceil(s*delta/(2b+T))=ceil(s/2),

because s*delta/(2b+T)=s/2-s(2p+1)T/[2(2b+T)] differs from s/2 by a positive number <1/2. Thus r=sm+q, 2q>=s and q<s. Also D=p, k=b-p, ell=2s+p-1. The uniform bounds of (A) follow: b>=2p+4, ell>=2; r-c>=(s-1)b+(s-2)p-2s+1>=floor((k-1)/2). Both surplus conditions follow from delta<b,
    B+2D+1+2q>b,
    k+ell-3+2q=b+2s-4+2q>b.
The strict upper bound (2s-1)(b-1)-c=(2s-2)b-4s-2p+2>0 follows from the same b bound.

For E=ab-r=s(b-p)-q,
    E-(s-1)L=b-sp-q-2(s-1)^2>0,
    f(s)-E=s(s-1+p)+q>0.
The first inequality follows from b>=s(2p+1)T+1>=sp+s+2(s-1)^2+1, using T=4s+2p-3 and s>=3, p>=0, and q<s. Hence this is the canonical negative layer t=s-1. As b increases, delta grows without bound, with q=ceil(s/2), never divisible and beyond G37 (delta 1 or 2; in fact delta>2 by the chosen b bound). Both s and p may also grow arbitrarily. We do not assert disjointness from every prior sufficient condition.

## 3. G38B: middle-axis symmetry of equal-count and G37 theorems

For sorted 4<=a<=b<c<(a-1)(b-1), c>a+b-2, let b=2s>=6 and use A=b, B=a, C=c in the split. The original cyclic-even and G37 manuscripts were written for A<=B; their proof does not need this comparison. We explicitly check the only numerical inputs.

For r divisible by s, m=r/s. Then m>=2BC/(L+C)>B. Since r> C (ABC/(L+C)>C follows from AB>L+C), sm>C. Since C>L and A=2s>=6,
    C-2BC/(L+C)=C(L+C-2B)/(L+C) > (2s-2)/2 >=2.
Also m<2BC/(L+C)+1/s, so m<C. Finally L+C<2sB, so 2B-m> L/s-1/s, and L>=2s+2 implies K=2B-m>=3 (since s(2B-m)>L-1>=2s+1). Thus 0<D, K<B, and the cyclic-even §1–3 proof applies unchanged: its remaining inequality for the common-line case is derived from w<=s-3 and m(L+C)>=2BC; no comparison A<=B is used there.

For integer m with delta=2BC-m(L+C) in {1,2}, r=sm+1 as 0<s delta/(L+C)<1. As in G37, m>B (otherwise delta>=B(C-L)>=4); m<C; K=(2BL+delta)/(L+C)>L/s>2, so K>=3 rather than the sorted-case K>=4. Put H=sK-L>=1, v=sm-C; then Kv=mH-delta, m-K=2D>=2, hence v>=H. Every step in G37 requires only K>=3, m>B, m<C, and v>=H. In particular w=floor(D/(K-2))<=s-2, its last-partial subset bound j=ceil((H+2)/2)<=K and j-1<=v remain valid at K=3. The exact marker and rank-one exclusions therefore extend. The resulting full tangent rank is invariant under factor exchange and yields H3 in the original sorted format.

This proves H3 also for odd a (if b even) under either the b/2 divisibility or the two small deficit gates. G38A itself also permits this middle-axis choice without further argument.

Explicit odd-short-axis negative family: for arbitrary h>=2, n>=h+1 set

    a=2h+1, b=2hn, c=(2h+2)n+2h+1.

Use A=b, B=a, s=hn, m=a+1=2h+2, k=a-1=2h, L=a+b-2. Then kc=mL+2, i.e. delta=2, hence r=s*m+1 and E=hb-1. We have b>=a, c>L by 2n+2, and
    (a-1)(b-1)-c=(4h^2-2h-2)n-4h-1>0.
Also E-(h-1)L=b-(h-1)(2h-1)-1>0 and f(h)-E=h^2+1>0. Therefore standard t=h-1 is negative and H3 holds for all h,n. This includes odd a of unbounded size, with b even and r not divisible by b/2. It is not an all-odd-a theorem.

## 4. G38C: exact clipped cyclic gate (arbitrary nonzero remainder)

In the setting of §0 let 1<=q<s be arbitrary. In fact m>=B, k>=3 and m+1<C automatically: since r=sm+q,  m<2BC/(L+C) and m>=B follows from 2BC/(L+C)>B; k>2BL/(L+C)>L/s>2; and C-2BC/(L+C)>(2s-2)/2>=2. Thus all target K_g>=2, all group counts >=B and strictly below C.

For any directed cycle on q high and s-q low group types, define an effective number of donor tests per label
    d_eff(g,h)=min(M_h-B+2, 2B-M_g).
Then the following exact gate implies H3:

    r-C>=floor((k-1)/2),
    M_h*d_eff(g,h)+2(r-M_g-M_h) >= (2B-M_g)(C-M_g)
    for every directed consecutive source h, receiver g.       (C)

The cycle is an ordinary integer type assignment, not an existence assumption about a tensor determinant. For a deterministic gate, alternate high and low until the minority is exhausted, then append the majority tail; close the cyclic order. In particular this uses both cross types and only same-type edges of the majority (no same-type edges at equality). This statement includes (A) but does not need D+4<=k or 2q>=s. It permits equality and clipping.

Proof: If M_h-B+2<=K_g, the unequal rank lemma applies as above. If M_h-B+2>K_g, use the quadratic perturbation and D_h=M_h-B markers, with one retained exponent before each marker and initial block of B-D_h=2B-M_h>=2 positions. Select K_g-2 predecessor coordinates and project their first-component quotient images to independent directions and the two ordinary constant-coordinate images to the last two directions. The other predecessors need not be used. Thus K_g vector rows at every donor label span the entire target quotient: they are true divided-difference rows plus ordinary rows. For arbitrary projected third vectors in general position this kills all target evaluations at donor third vectors, giving rank K_g*min(M_h,L_g)=min(M_h*d_eff,K_g L_g). This proves the clipped partial rank without a false assertion that more than K_g independent vector rows occur at a label. All quotient/pencil freedom and ordinary-pair arguments in §1 apply, including square pencils. The number of free ordinary pairs is exactly r-M_g-M_h and the common-line exclusion uses the first gate in (C). Thus (C) proves every target rank and the actual tangent witness.

An explicit clipped negative family beyond (A): for s in {3,4}, n>=100, set
    a=2s, b=2n+1, c=3b+6s-15, m=3n.
Here T=L+c-4b=8s-17, delta=3(b+T)/2, k=n+2, D=n-1, and q=ceil(s*delta/(4b+T))=2. Indeed s*delta/(4b+T) tends to 3s/8 from above, and is strictly between 1 and 2 for n>=100 (substitute s=3,4). Thus D+4=n+3>k, violating (A), and delta>2. The cycle with two high groups and s-2 low groups has no low-low edge. A high donor to a low target gives d_eff=k; a low donor to a high target gives d_eff=k-1. For both cross directions L_g-M_h=6s-13>0 and 2N_g=6(s-2)n+2. Their required residual capacities are at most (n+2)(6s-13); the difference is n+28-12s>=0. In the high-high direction (only s=3) L_g-M_h=6s-14 and 2N_g=6(s-2)n, so the slack is at least n-2(6s-14)>=0. The condition r-C>=floor((k-1)/2) holds as r-C=3(s-2)n-6s+14. The strict format and c>L follow by direct subtraction. Finally E=sn+2s-2, L=2n+2s-1, so L<E<f(2)=2(L-1) for both s=3,4 and n>=100. This is a negative canonical t=1 family, and its rank is nondivisible. This family is beyond (A)/G37; no priority or total difference-set claim against the rest of the ledger.

No claim is made that a cyclic one-donor architecture is sufficient at every format. In particular (C) can fail for arithmetic reasons; that would not be a counterexample to H3.

## Scope and dependency notes

A/B are new extensions of the prior actual-pair method. Fixed dependencies include the intermediate partial interpolation lemma and the polynomial bin proof, not their final equal-size assumption. Arithmetic/genuine-rank regressions are distinct from the arbitrary-dimension proofs. No claim of closure for all q, odd/odd axes or general negative/Gale, no Lean check, independent full-archive audit, external referee review or official acceptance.
