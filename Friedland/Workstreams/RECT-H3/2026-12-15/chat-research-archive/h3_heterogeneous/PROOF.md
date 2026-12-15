# Rectangular H3: directed-cross graphs and heterogeneous perfect-budget routing

2026-12-15 JST. Paper-level partial results, NOT the unrestricted H3. This continues h3_one_axis_joint/PROOF.md, h3_full_receiver/PROOF.md, h3_primal_cross/PROOF.md and the earlier overowned-rectangle work. The major gain is to remove a single common packet width and its associated bound on the *reduced denominator*, by using heterogeneous packets and routing their actual crossing constraints without wasting edges. It does not remove all arithmetic and dimension gates. No Lean verification, official submission, GitHub mutation or exhaustive historical novelty audit.

## 1. Exact target and setup

The original Left to Solve H3 requires for every 4<=a<=b<c<(a-1)(b-1) an integer-coordinate full tangent witness with n=ceil(abc/(a+b+c-2)) rank-one owners. The factors are bounded by 2abc. Write L=a+b-2, R=n, E=ab-R. In a mixed problem we permit R generic radial labels even when only m<=R have participating third factors. Work over C, with A=C^a, B=C^b, all bilinear.

Let (x_i,y_i) be R actual generic pairs, W their common radial annihilator, K_i the subspace of W killing the full row x_i and column y_i. For E>=L, dim W=E, codim_W K_i=L; for S of size s<=a, dim D_S=dim intersection_(i in S) K_i=d(s)=[E-sL+s(s-1)]_+. This is obtained by quotienting the two s-dimensional spans and imposing R-s generic rank-one scalar tests. These tests are independent until the quotient fills since decomposable tests span the dual. All finite local rank opens intersect in the common irreducible space of actual pairs. For local third factors z_i, the actual conormal is the space of W-valued linear maps F on the third axis satisfying F(z_i) in K_i.

## 2. The directed-cross graph lemma (the new local extension)

Take one sender of s genuine labels S, J=d-1 receivers T_j of sizes t_j>=1, disjoint from one another and S. Assign distinct weights lambda_ji within each receiver. Write M=s+sum_j t_j, T=max_j t_j. Extra U distinct labels outside these owners carry an arbitrary simple directed graph G (no loops) of N edges, not necessarily symmetric, disjoint squares, stars, or even a disjoint union of components. Use edge (i,k) for F(x_i,y_k)=0. Let Delta_in be maximum indegree. Suppose

    3<=d<=a, a>=s+2T, s>=1,
    M+U<=min(b,R), s+Delta_in<=a-1 (omit if U=0),
    R>=(d-1)(a+b-d), E>=L,
    E<=t_j L-t_j(t_j-1) for each receiver j.

The actual lifted relation space P consists of (F,H_1,...,H_J) in W^d with
    F in D_S,
    H_j-lambda_ji F in K_i (i in T_j),
    F(x_i,y_k)=0 for (i,k) in G.
Then

    dim P = [dE-ML+s(s-1)-N]_+.                         (1)

In particular projection onto F uniquely determines the tuple, since every D_(T_j)=0. Thus the transfer from D_S to full receiver quotients plus graph coordinates is of maximal possible rank. Unlike the prior one-axis theorem, the graph may have edges between different assigned clusters or even only one orientation of an unordered pair.

Proof. Let q be the dimension of the span of the component forms. Normalize the second vectors of the M+U marked labels to different coordinate vectors; this is valid on a nonempty generic open since M+U<=b. Keep all x_i full spark. A family of tests x_i tensor ell_i is independent if, in a coefficient covector basis, each last-nonzero-coordinate pivot class has <=a labels; this follows by descending elimination on the highest pivot and independence of the corresponding x_i. After quotient by a marked x_k the bound becomes a-1. This criterion is uniform for all covectors with the pivot-count property.

For q=d, write u_0,...,u_J for the coefficient covectors. Full owners have covectors u_0 on S and u_j-lambda_ji u_0 on T_j. In an ordinary unmarked column there are M independent first-arm tests. For an owner column k, impose d radial conditions at x_k and a-1 further own second-arm conditions, then all first-arm tests in the quotient by x_k and the own covector. The latter quotient collapses parallel covectors; remaining pivot classes still have size <=a-1 (if k is a receiver owner, its own class combines with S, size s+t_j-1). The sole nontrivial parallel class before quotient is S. Consequently the dimension after all M owner constraints and their d radial tests is d(ab-M)-ML+s(s-1).

Now for each extra marked column k, impose d radial conditions at x_k. In the quotient by x_k impose the previous M first-arm tests and precisely its indeg(k) graph tests (x_i mod x_k) tensor u_0 at distinct other labels. The pivot class 0 has size s+indeg(k)<=a-1; all other pivot classes size <=a-1. Thus there is exact independence, even for overlapping graph cycles or arbitrary directed edges. The drop for this column is d+indeg(k) relative to the unmarked column. After all extra marked columns the dimension is

    d(ab-M-U)-ML+s(s-1)-N.                              (2)

Every one of the R-M-U remaining actual pairs imposes at most d linear tests. This gives the lower bound (1).

For an upper bound on the full-span stratum, recall the common radial codimension lemma from the prior one-axis manuscript. For generic R actual pairs the projective rank-r locus in W has dimension <=r(a+b-r)-R-1: fixed nonzero rank-r matrix parameter dimension r(a+b-r)-1 and each freely varying pair costs one. The radial gate R>=(d-1)(a+b-d) yields dim rank-r stratum in every q-dimensional span V<=W, q<=d, <=r-1 for r<q, <=q-1 otherwise. Hence the incidence of [F] in P(V) and x in its left radical has dimension <=a-1. If evaluation at x has rank e<q, its projective fiber has dimension q-e-1, so such x have dimension <=a-q+e and y imposes e independent tests. For e=q the cost is q directly. Thus simultaneous vanishing on all forms costs at least q dimensions for a freely varying radial pair. In joint incidence count one restricts component spans to those intrinsic rank-stratum bounds first; every final solution over generic radial data meets them. The remaining free radial pairs then legitimately cost q each even though the surviving forms depend on the radial data. At full rank, (2) gives generic projective fiber dimension <=dE-ML+s(s-1)-N-1.

Lower ranks cannot give nonzero solutions. The proof is the previous one-axis exclusion; include details for completeness. F=0 forces all H_j=0 because all d(t_j)=0. If H_j is proportional to F, distinct weights force F in D_(s+t_j-1)=0 since s+t_j-1>=t_j. Thus q>=2. For any q<d, choose q-1 basis receivers with F and one additional dependent receiver, retain all R original radial pairs, but omit all other owner arms and graph edges. This projected (q+1)-tuple has rank q. The parameter cost of its q-plane component relation is dim Gr(q,q+1)=q. In coefficient basis u_0 and these q-1 receivers, the extra receiver has covectors w-lambda_i u_0 with w independent of u_0. In an unmarked column the last pivot class containing its extra covectors has size at most 2T. Quotient by a sender covector: the same bound holds. Quotient by a basis receiver covector: its other labels join S, and the extra class can add at most T to a pivot, giving <=s+2T-1. Quotient by an extra receiver covector: eliminate a basis direction in w mod u_0; the other extra labels and possibly the eliminated basis receiver join an existing class, again <=s+2T-1. Zero covectors impose no tests. All these bounds suffice after quotient by x_k. The extra receiver can be parallel only with labels of a single basis receiver; because weights in each are distinct, at most T matching pairs occur, hence at most 2T ordered parallel pairs besides the s(s-1) sender loss. The marked column count, Grassmannian parameter and the common radial lemma bound projective generic fiber dimension by
    qE-mL+s(s-1)+2T+q-1
for m=s+sum of sizes of q selected receivers. With t_min=min t_j, E<=t_min L, m>=s+q t_min, this is at most
    -sL+s(s-1)+2T+q-1 <= -1,
since a>=s+2T, b>=a, q<=a-1; explicitly L-(s-1)>=2T+b-1 and s>=1, so the expression <=q-b<=-1. Thus no such lower rank for generic data. Combining with the count lower bound proves (1). The proof uses genuine simultaneous radial evaluations throughout.

## 3. Arbitrary heterogeneous packet routing theorem

For original H3 take any finite list of packets p=1,...,B with widths d_p>=3, one sender size s_p, and receiver sizes t_pj. Sum widths c and total M_p=s_p+sum_j t_pj <= n; use disjoint actual owner labels. Put
    D_p=d_p E-M_p L+s_p(s_p-1).
Each packet has the local data of Section 2. On each sender p, order its s_p labels 1,...,s_p. For each h=1,...,s_p-1, assign the h-th leading star to some OTHER packet tau(p,h) (or leave unused). That star consists of BOTH ordered crossings (h,k),(k,h) for all k>h. Its capacity is 2(s_p-h). The assigned stars are disjoint in edges, even when they overlap in vertices. Let G_q be the union of directed edges assigned to target q, optionally with selected edges discarded. U_q is the number of actual external labels incident to that graph; N_q its edge count. There is no requirement that all d_p be equal, or that c be divisible by any particular width. If each local Section 2 gate holds with G_q (including U_q and maximum indegree), the actual H3 conormal has the upper bound

    rho <= sum_q [D_q-N_q]_+.                           (3)

In particular it is zero whenever N_q>=max(D_q,0) for all q.

Proof. At epsilon=0 use mixed third vectors e_(p,0) on sender S_p and e_(p,j)-lambda_ji e_(p,0) on each receiver T_pj. For sender label h<s_p assigned to q perturb to e_(p,0)+epsilon^h e_(q,0); if unassigned, one may use epsilon^h e_(p,0) instead (or keep the label unperturbed when no constraints require its leading star). For the last label keep e_(p,0). The receiver factors stay unchanged. For any assigned star h and partner k>h, subtract the actual two own-arm constraint equations at x_h tensor y_k. Their difference is the evaluation on z_h-z_k. After division by epsilon^h its limit at zero is the row evaluating F_(q,0)(x_h,y_k). Reversing h,k gives the other directed crossing up to sign. If h and k assigned to the same target, the coefficients are epsilon^h-epsilon^k and normalization still works. At every nonzero epsilon these normalized rows are actual row consequences. At zero they append exactly the prescribed extra graph rows, and the original zeroth order rows are the mixed local constraints. All local rank opens hold for the SAME actual n radial labels, as proved by the finite intersection argument. At zero the augmented system decomposes by packets and its corank is exactly the RHS of (3). A minor stays nonzero for some nonzero epsilon. Since appended rows are genuine row consequences, the original mixed conormal obeys (3). Any unused n-sum M_p labels already contribute radial constraints and can be promoted to full owners without reducing span. If rho=0 a nonzero abc-by-abc tangent minor of total degree <=2abc gives the finite integer grid required by H3, via univariate degree bounds in each coordinate. QED.

This theorem generalizes the previous single-ratio cyclic construction. It is a sufficient routing theorem, not a proof that routing always exists. At perfect budget with exactly n owners, sum D_p=sum s_p(s_p-1). Thus when each D_p>=0 a successful exact allocation must use every crossing, no wasted stars, and every N_p=D_p. The stars permit unequal allocations; disjoint clusters in a three-label group would lose four of its six crossings if split 2+1. The earlier crossing-only literature in our own files already contains ordered-star ideas; this result combines them with the simultaneous FULL receiver rank theorem and arbitrary directed graph column count.

## 4. Explicit unbounded perfect family beyond the reduced-denominator gate

Let h=7+14v for ANY integer v>=0, and set

    a=3h, b=6h-11, L=9h-13,
    E=4L-14, n=ab-E,
    c=L(h-2)/2, d=(9h-21)/14.

Then the original rectangular H3 holds, with exact perfect budget, although the reduced denominator of E/L=n/c exceeds a.

Arithmetic: a<=b, L even, all integers. ab=h(2L-7)=h E/2, so n=E(h-2)/2 and c E=n L, hence n(L+c)=abc. Also b<c follows for h>=7 from c-b=(9h^2-43h+48)/2>0. Since E>=2L, c=ab L/E-L<=ab/2-L<ab-L-1=(a-1)(b-1). Thus strict H3 holds. gcd(L,E)=gcd(L,14)=2 because L=50+126v. The reduced denominator is L/2=(9h-13)/2>3h=a. No single equal packet width <=a can attain this ratio at perfect budget.

Use B=7(h-2) packets, divided into h-2 identical groups of seven. Each group has three short packets of width d and four long packets of width d+1. Every packet has sender size s=3 and each recipient size t=4. A packet of width w has M=3+4(w-1)=4w-1 owners and
    D=w E-(4w-1)L+6=L-14w+6.
Since L=14d+8, short packets have D=14 and long D=0. The total width is (h-2)(7d+4)=c and total owners (h-2)(28d+9)=n. Each size-3 sender provides exactly two leading stars of capacities 4 and 2. Denote the short packets A,B,C and long packets D,E,F,G. The following routing uses ALL stars:

    source   capacity 4   capacity 2
    A        B            B
    B        C            C
    C        A            B
    D        A            A
    E        A            B
    F        B            C
    G        C            C

A receives 4+6+4=14; B receives 6+2+2+4=14; C receives 6+2+6=14. The three short targets receive external labels from at most 4 source packets (so U<=12; use the weaker U<=15). Others need none. Maximum indegree <=2; a>=21>3+2*4, a>=3 and d+1<=a. M_short+15=4d+14<=b for h>=7 (substitute d); M_long=4d+3<=b. R=n>=b as immediate from n=18h^2-69h+66; the same quadratic is >=8h^2 for h>=7. Therefore n>=d(a+b-d-1), since d<9h/14, a+b<9h and 81/14<8. This implies every radial gate, also the short packet gate by monotonicity on w<=a. Finally E=4L-14<=4L-12. All local hypotheses of (1) hold and every D_q-N_q=0. By (3) H3 is proved for this infinite family. No finite computation is needed.

At h=7: (a,b,c,n)=(21,31,125,465), (E,L,d)=(186,50,3), E/L=n/c=93/25, reduced denominator 25>a=21. There are 15 width-3 and 20 width-4 packets; every seven-packet unit uses 25 axes and 93 actual owners. The width-3 packets have demand 14, the width-4 packets zero. The same fixed seven-packet pattern works for arbitrarily large parameter h, and the denominator grows unboundedly beyond a.

## 5. Verification, sources, and remaining scope

check.py constructs actual radial and mixed owner vectors over GF(1009); see verification.log. Testing supports the symbolic argument but is not used in it. Section 4 is a symbolic proof for every h in the progression, not an induction from 1000 numerical cases. The literal mixed test has nonparticipating actual radial pairs; it checks the actual finite-epsilon conormal, not just the augmented limit.

Sources reopened: original exact H3 https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 (H3.R1.H1 proved, H3.R1.H2 open on retrieved page); Friedland arXiv:0805.3777 https://arxiv.org/abs/0805.3777 ; Abo--Ottaviani--Peterson, arXiv:math/0607191 https://arxiv.org/abs/math/0607191. Previous local h3_one_axis_joint, h3_primal_cross, h3_full_receiver, previous/friedland_h3_overowned_rectangles. No claim the specific family was not previously covered by unrelated approaches.

Remaining gates: the number of marked second directions M+U<=b, local width d<=a and radial incidence gate, receiver zero-kernel condition, and the existence of a feasible heterogeneous allocation for arbitrary integers a,b,c. In particular at exact budgets an odd D_p cannot be filled using only complete two-direction stars (all capacities even). Selecting one directed edge is allowed locally, but discarding it cannot solve an exact global budget with no slack. Splitting the star via a genuinely multi-source leading direction would require another joint-rank theorem. This note does NOT claim general H3 or universal routing is proved. It eliminates the earlier necessity of a common small denominator in this architecture, not every remaining constraint.

## 6. Additional local relaxation: width 1 and 2, and component-labelled edges

The exact count (1) extends to d=1 with no receivers, provided s<=a, M+U<=min(b,R), and the same extra-column constraint when U>0. In this case the column count preceding (2) is a scalar count (all sender covectors parallel). The remaining scalar radial evaluations are independent until this bilinear space vanishes. There is no lower-rank stratum other than zero, and no radial gate. For d=2 with one receiver of size t, replace a>=s+2t by the weaker s+t<=a; retain M+U<=min(b,R), the extra-column constraint, E>=L, E<=tL-t(t-1), R>=L. The full-rank count uses only s+t<=a. The lower-rank case would have H proportional to F, already ruled out by D_(T)=0 as in Section 2. Thus heterogeneous assemblies may freely include widths 1 and 2 obeying these local conditions alongside widths >=3.

For every allowed d, one may also assign each directed edge a component index j in {0,...,d-1}, imposing H_j(x_i,y_k)=0 with H_0=F. An edge may be used once per distinct component; repeated triples (i,k,j) are forbidden. The count N is the number of such triples. Replace the indegree gate by the per-column, per-component gate
    s+indeg_0(k)<=a-1,
    t_j+indeg_j(k)<=a-1 (1<=j<d)
for every extra column k. In the full-rank quotient test in (2), an incoming edge on component j adds x_i tensor u_j, in pivot class j. The owner covectors with pivot 0 are the s sender labels, while those with pivot j are the t_j receiver labels; every added test in the same class has a distinct extra x_i. Hence the count remains exact. No change to the lower-rank exclusion (which discards all extra edges) or the common radial incidence argument is necessary. Therefore both (1) and (3) remain valid with the generalized local gates, allowing each leading star to target ANY component of a different packet, not just its sender component. In (3) the target third factor is that component's basis vector, and all normalized equation arguments are unchanged, including the case of two star targets in the same packet. This may relax per-column capacity further without imposing fake independent tests.

Executed verification summary: 30 overlapping directed graphs; 16 additional exact checks (8 positive and 8 zero corank); 30 component-labelled graph checks, six each for widths 1 through 5, 17 with positive corank; all four distinct local family packet profiles at h=7; literal 14-axis mixed 4-packet system with 207 true radial labels and rank 2184 in a 2184-dimensional W-valued conormal; 1000 arithmetic family members. All passed. The literal mixed test is not the full original 125-axis first family member; its purpose is to independently check the heterogeneous star deformation. The first family member follows from symbolic theorem and all local rank opens, without constructing its large dense tangent matrix.
