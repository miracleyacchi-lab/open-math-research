# Multi-active Fourier perturbation: arbitrary middle width
2026-12-02 JST. Descriptive ID FOURIER-MULTI-ACTIVE-20261202. Mathematical proof M; exact finite checks C; Lean P; original Friedland conjecture O. This proof is self-contained and does not use the earlier F031/F034 local existence assertions. Literature novelty and counts of previously unsolved formats are unverified.

## Theorem
Let k>=2, t>=0, L=1+kt, h=1+L(k-1)=k+k(k-1)t, a=h+k. For every integer b>=L+1+k put

    c=(h/k)(a+b-2), r=hb.

Then grank_C(a,b,c)=r. In particular this holds for every b>=a, with no congruence restriction on b. Those ordered formats satisfy c>=b and c<=(a-1)(b-1). The equal-private-width subfamily b=L+1+kd=2+k(t+d), c=h(L+1+d) (d>=1) is a special case. k>=3,t>=1 genuinely extends the multi-active construction beyond the two-active case, but novelty versus all other proofs is not claimed.

## 1. Tangent rank and Fourier transform
Let A,B,C have dimensions a,b,c. For r factor triples, let M(H) record H(-,y_l,z_l), H(x_l,-,z_l), H(x_l,y_l,-), for a dual tensor H and l=0,...,r-1. Full column rank of M proves dominance of the r-term rank-one sum map by its differential over C. The generic rank is then at most r. The dimension bound gives grank>=ceil(abc/(a+b+c-2)). These facts are the standard differential criterion used for the Friedland problem.

For exponents alpha_i,beta_j,gamma_v in Z/r and a primitive rth root zeta, take factors with coordinates zeta^(l alpha_i), zeta^(l beta_j), zeta^(l gamma_v). Invertible Fourier transforms on l in each equation type, relabeling the output by adding the free coordinate's exponent, give a direct sum of incidence blocks M_T. Its columns correspond to triples with alpha_i+beta_j+gamma_v=T mod r; each column has a one at its three coordinate rows. Perturb only y:

    y_l,j(eps)=zeta^(l beta_j) [1+eps sum_{p=1}^L eta_j^(p) zeta^(l s_p)], s_p=p(k-1).

The matrix is linear in eps. The derivative sends a source column of weight T to the first and third rows of weight T+s_p with multiplier eta_j^(p). If this derivative is injective from ker M(0) to coker M(0), M(eps) has full column rank over C(eps): a hypothetical nonzero Laurent-series kernel element has leading coefficients H0!=0,H1 satisfying M(0)H0=0 and M(0)H1+M'(0)H0=0, contradiction. Thus some complex eps works. This sufficient criterion makes no claim about higher-order perturbations or about all exponent choices.

## 2. Choice of exponents with unequal private widths
Choose positive integers d_0,...,d_(k-1) summing to D=b-(L+1)>=k. On Z/b with representatives 0,...,b-1, let S={0,...,L}. Partition the complementary interval into consecutive nonempty private intervals P_(k-1),P_(k-2),...,P_0 in that descending order, with lengths d_i. Define C_i=S union P_i. Use x exponents 0,...,h-1 together with h,...,h+k-1 (the first k residues have a second exponent); y exponents hj, j=0,...,b-1; z exponents hv+g for g in Z/h and v in C_(g mod k). All coordinate exponents are distinct within their respective axes. Since k divides h, the third dimension is

    sum_g |C_(g mod k)|=(h/k)(k(L+1)+D)=(h/k)(b+h+k-2)=c.

Also c<=r follows from b>=L+1+k, since a+b-2<=kb is equivalent to (k-1)b>=h+k-2=(k-1)(L+1). Each weight block has c + sum_{u=0}^{k-1}|C_((w-u) mod k)| = c+b+h+k-2 = a+b+c-2 columns. This uses periodicity and does not require equal private widths.

## 3. Exact flow description of every weight kernel
Write T=hq+w, 0<=w<h. For a z-coordinate with exponent hv+g, its first x-residue u=(w-g) mod h determines the y index j=q-v-1_{u>w} mod b. If u>=k there is only one column involving that z coordinate, so its entry in H vanishes by the z-row equation. For u<k the two columns (x exponent u or u+h) have y indices j,j-1; the z-row equation forces them to be F_u(j),-F_u(j). Set F_u(j)=0 when the associated z coordinate is absent. Thus its support is in

    J_u=q-C_((w-u) mod k)-1_{u>w} mod b.

The first x rows give sum_j F_u(j)=0 for all u. The y rows give sum_u F_u(j)=sum_u F_u(j+1). The constant must be zero because the group sums vanish (characteristic zero), giving exactly

    sum_j F_u(j)=0,    sum_u F_u(j)=0.

Conversely these equations give every kernel vector. After the bijection j->q-j of Z/b, the support sets are C_i or C_i+1; each color i appears exactly once. If w>=k-1 no color is shifted. If 0<=w<k-1, precisely colors w+1,...,k-1 are shifted by +1, because k|h. For each weight the support covers all b positions and all active groups share at least the L positions 1,...,L (in the transformed coordinates), hence the bipartite incidence graph is connected. Its flow dimension is sum_i |C_i|-(k+b-1)=h-1, using the rank k+b-1 of the incidence equations of a connected bipartite graph (sign change on one vertex class).

## 4. Independent Fourier directions for all active groups
For a target weight U and residue j0 mod h define lambda_(U,j0) as the sum of first rows at x residue j0 minus the sum of third rows at z residue U-j0. Each lambda is in the left kernel of M_U. For a source T and mode s_p, put W_u=sum_j F_u(j)(eta_j^(p)-eta_(j-1)^(p)), with W_u=0 for u>=k. The source flow constraints imply sum_u W_u=0. The vector of target lambda values is exactly (I-S_shift^s_p)W, with S_shift e_i=e_(i+1 mod h). Indeed a source contribution at x residue u has the same weight at its matching z residue T-u, but its negative target label is U-(T-u)=u+s_p. Thus it contributes W_u(e_u-e_(u+s_p)).

Let D_i=e_i-e_(i+1) in C^h. The source W belongs to span(D_0,...,D_(k-2)). The images of this space under I-S_shift^s_p have as columns D_i-D_(i+s_p), 0<=i<k-1. The total h-1 columns over p=1,...,L are linearly independent. To see this, view the pairs (i,i+p(k-1) mod h) as edges on h vertices. For p<L they attach disjoint new vertices to each of the initial k-1 vertices; the last p=L attaches vertex h-1 to 0 and joins each i>=1 to i-1, since L(k-1)=h-1. These edges are a connected tree (also when L=1). Their differences in the coefficient space of the D_i span its sum-zero hyperplane. The map taking coefficient vectors to sum_i v_i D_i has kernel precisely the constant vectors, which meet the sum-zero hyperplane only at zero over C. This proves the asserted independence.

At target U each mode s_p receives exactly one source T=U-s_p mod r. Because the mode image spaces just proved are a direct sum, vanishing of all target lambda values forces each individual W(T,p)=0. This argument accounts for all source-target couplings; it is not a claim that independent local blocks can be chosen separately.

## 5. Moment equations eliminate every flow, including cyclic wrap
Choose eta_j^(p) with cyclic differences b*j^p - sum_{j'=0}^{b-1}(j')^p, for p=1,...,L, which exist because the differences sum to zero. Then W(T,p)=0 gives all moments sum_j j^p F_u(j)=0, separately for each group. The p=0 moment is the original group sum. A group supported on at most L+1 distinct positions is killed by Vandermonde independence. Use the bijection v'=q-j only to describe supports; moments use the original j, which remain distinct for distinct v'.

If there is no wrap, positions outside S belong to exactly one group, so all flows are supported on S and vanish.

If 0<=w<k-1, shifted colors form a contiguous block of private intervals P_(k-1),...,P_(w+1) immediately after S. Shifting them all by +1 has the following exact effect:
- the common interior 1,...,L is in every group;
- position 0 can be shared only by unshifted groups, and L+1 only by shifted groups;
- the first position p0 of P_w is shared by precisely the last shifted private group w+1 and the first unshifted private group w;
- all other private positions belong to exactly one group. The shifted common S+1 fills the only position vacated at the beginning of the shifted private block. No shifted private interval wraps through b, because P_w,...,P_0 are nonempty and unshifted.

At a singly covered position the flow must vanish by sum_u F_u(j)=0. Consequently every group other than colors w,w+1 has at most L+1 possible nonzero positions and is killed by its L+1 moments. For the two remaining groups, the column-sum condition forces support on their intersection: the L common interior positions and the one collision p0. These L+1 positions are distinct, so the remaining groups vanish as well. This includes the edge cases of one shifted or one unshifted color and k=2. Therefore the projected first variation is injective on the entire original Fourier kernel.

## 6. Rank equality and relation to the old construction
Section 1 proves grank<=hb. Because c=(h/k)(a+b-2), we have a+b+c-2=(a/k)(a+b-2) and abc=hb(a+b+c-2). The lower bound is exactly hb, proving equality. For b>=a, c>=b (indeed c-b=(h-1)(L+1)+(h/k-1)D>=0); the critical boundary difference is (a-1)(b-1)-c=(a-1-h/k)D-1>0 for D>=k. The proof also works in the stated smaller-b range after permuting axes.

Projection to c'=c-delta>0 proves grank<=hb for every smaller width; equality if (hb+1)delta<a+b+c-2. This follows from r-abc'/(a+b+c'-2) = r(a+b-2)*delta/[c(a+b+c-2-delta)] = kb*delta/(a+b+c-2-delta). Thus the exact plateau criterion is (kb+1)delta<a+b+c-2 (the preceding stronger sufficient criterion with hb also works). In particular this may cover several widths, but does not remove the r divisible by b constraint.

Comparison with simple disjoint-width>=2 F034 budget only: for h>k, splitting a fails because c>b+2h-2, with difference (h-1)(L-1)+(h/k-1)D>0; splitting b fails because 2(ac-r)-a(a+c-2)=(h-k)(c+a-2)>0. Splitting c at perfect dimension forces every block n_i to have integer marks n_i*k*b/(a+b-2), so (a+b-2)/gcd(k*b,a+b-2) divides n_i. Since gcd<=k(a-2), if a+b-2>a*k*(a-2) then no n_i<=a is possible. This is an infinite subfamily not covered by that specific budget. Other prior methods may overlap. No claim of newly solved format counts or literature novelty.

## 7. Exact checks and current limits
Run `python verify.py --literal`. Requires NumPy, and SymPy for literal checks. Independent modular arithmetic regression: 72 format/prime pairs with k=2..5,t=0..2 and three private-width assignments, 2916 flow weights (q=0,1,b-1 and all w); incidence rank and full moment rank checked. Actual Fourier matrices: 14 format/prime pairs, 272 source blocks, including all 81 weights for (k,t,d_i)=(3,1,[1,1,2]) over both GF1009 and GF1013. Direct evaluation of actual shifted derivative, target direction span and joint moment rank, not only dimension counting. Actual untransformed polynomial Jacobian: (4,5,7), r10, GF101 rank140/140; (6,6,10), r18, GF109 rank360/360. These two literal checks are small overlap cases, not full-size direct certificates for k>=3,t>=1. The mathematical proof is Sections 1-6, not finite extrapolation. No Lean or lake executable available; no kernel acceptance. The prior source files and shared ledger were attempted via GitHub but API returned HTTP 429; no verified update claimed in this local manuscript. No official PR changes. Original conjecture remains open. The major outstanding constraints are h=k mod k(k-1), r=hb, and the particular complete dimension relation. Arbitrary perfect/nonperfect formats are not covered.

Sources: Friedland arXiv:0805.3777, Conjecture 5.1; Abo-Ottaviani-Peterson arXiv:math/0607191; FormalConjectures `TensorRank.isGenericRank_of_le_critical` https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; earlier local FRIEDLAND_FOURIER_GLOBAL_20261202.zip, THEOREM.md sections 1-2. Shared ledger https://github.com/miracleyacchi-lab/open-math-agents/blob/research/friedland-shared-ledger/diagnostics/FRIEDLAND_SHARED_LEDGER.md (last readable F045, current read failed). Prior literature novelty not fully audited.
