# Direct-product Fourier partition theorem

2026-12-02 JST. ID FOURIER-PRODUCT-PARTITION-20261202. M (mathematical proof), C (exact finite checks), Lean P, original conjecture O. No literature novelty or independent solved-format count claimed. Builds on the preceding two-stage Fourier argument, with a new product character group and partition criterion. Independent of F031/F034.

## 1. Statement

Let k>=3, q=k-1, h>=k be divisible by k, and write h=Lq+d with 1<=d<=q. Here we consider d>=2. Put m=k-d+1, a=h+k. Let P be a surjection from {0,...,k-1} onto {0,...,m-1}. Assume the following purely finite graph condition:

For every w in Z/k, the bipartite multigraph with vertices Z/d and {0,...,m-1} and one edge (u mod d, P((w-u) mod k)) for each 0<=u<k is connected. Since it has k edges and d+m=k+1 vertices, it is a tree (including no parallel-edge cycles).

For every b>=L+1+m, put c=(h/k)(a+b-2), r=hb. Then

    grank_C(a,b,c) = r.

In particular b>=a is admissible, and then a<=b<=c<=(a-1)(b-1); these are ordered critical Friedland formats. The proof is valid even for the stated smaller b, without claiming that their written order is the critical order. The identity abc=r(a+b+c-2) supplies the lower bound. We prove the upper bound by full rank of the actual rank-one sum Jacobian.

### Uniform arithmetic consequences (not finite extrapolation)

If m divides k, take P(i)=i mod m. Then gcd(d,m)=1 since d=k-m+1. Up to relabeling the right vertices, each w graph has edges (u mod d,u mod m), 0<=u<=d+m-2. For i=0,...,m-2 the edges i and i+d join the right residues i and i+d mod m through a common left vertex. These m-1 links form a cycle of step d modulo m with one link deleted, hence connect every right vertex (gcd=1). Every left residue has an edge, so the entire graph is connected. This proves the criterion for all such k,d.

The criterion is also preserved by appending nd singleton labels, for n>=0, replacing k by k+nd and m by m+nd while keeping d fixed. To see this, read the labels in the cyclic order w,w-1,... . Delete the new contiguous block of nd distinct singleton labels. The old labels are in a rotation of their old cyclic order; their position indices mod d differ from the old indices by a common translation. Indeed if the cut is outside the block the shift is either 0 or nd, and if inside the block all old labels have the same prefix shift. Thus the old edges still form a tree after relabeling left residues. Each new label adds a new right leaf and one edge. This establishes the new tree for every rotation.

Consequently, for every d>=3 and every divisor m0>=2 of d-1, the whole infinite sequence k=d+m0-1+nd (n>=0) satisfies the criterion. For each such k, ALL h divisible by k with h=L(k-1)+d are allowed, and ALL b>=a are allowed. Explicitly h=k[d+t(k-1)] for t>=0; there are infinitely many h. Examples beyond the previous remainder theorem include (k,d)=(6,4),(8,5),(10,6). The first gives h=24+30t, a=h+6, c=(h/6)(h+b+4), r=hb.

Four other explicit partition seeds, with zero-based labels, are:

    (7,3):  0,1,0,1,2,3,4
    (8,3):  0,1,2,3,0,4,2,5
    (7,5):  0,0,1,2,0,1,2
    (11,5): 0,1,0,1,0,1,2,3,4,5,6

Their finite tree conditions are checked by exact union-find over ALL rotations in verify.py, and the singleton-extension lemma gives the entire infinite sequence from each seed. These seed checks are exact finite certificates, not evidence substituted for the general theorem. In particular for d=3, (7,3) and (8,3) cover k congruent to 1 and 2 mod 3 for k>=7 and k>=8 respectively. Together with the previous d|k and d=q cases this covers d=3 for all k>=6, and k=4; k=5 is not obtained here. (The first two seeds overlap some other consequences; no disjoint count is claimed.)

## 2. Product character group and unperturbed Jacobian

Work over C. Let G=Z/h x Z/b; use characters chi_(u,v)(l,t)=zeta_h^(lu) zeta_b^(tv) for primitive roots zeta_h,zeta_b. Use one summand per (l,t) in G, hence r=hb. Take the exponent sets

    A={(u,0):0<=u<h} union {(u,1):0<=u<k},
    B={(0,j):0<=j<b}.

In Z/b choose a common set S of L+1 positions, m distinct label positions p_0,...,p_(m-1) outside S, and partition all other positions into disjoint private sets T_i, 0<=i<k (possibly empty). Define

    C_g = S union {p_(P(g mod k))} union T_(g mod k),
    C={(g,v):g in Z/h, v in C_g}.

The sum of |C_g| in any k consecutive residues is k(L+2)+b-(L+1)-m=b+h+k-2=a+b-2. Thus |C|=c and all exponent sets have the specified axis sizes. Unperturbed factors have coordinates chi_alpha,chi_beta,chi_gamma evaluated at the summand index. Take the dual Jacobian M, whose rows are the contractions H(-,y,z), H(x,-,z), H(x,y,-) of a dual tensor H at every summand. Fourier transform the row index (l,t) separately for each free coordinate, shifting the resulting weight by the exponent of that free coordinate. The unperturbed matrix is block diagonal by total exponent (w,Q) in G; each column has a 1 at its three coordinate rows of the corresponding block (normalized Fourier transform). Each block has c+(a+b-2)=a+b+c-2 columns.

For fixed weight (w,Q), each z coordinate (g,v) matches x residue u=(w-g) mod h. If u>=k the z-free row kills its unique column. If 0<=u<k there are two columns, with y indices j=Q-v and j-1 modulo b, respectively for x exponents (u,0),(u,1). By the z-free row their coefficients are F_u(j),-F_u(j). Consequently the full block kernel is exactly

    supp F_u subset J_u=Q-C_((w-u) mod h),
    sum_j F_u(j)=0 for each u,
    sum_u F_u(j)=0 for each j.

The x-free rows give the first sum condition; the y-free rows give equality of successive column sums, hence the second by the total sum zero. All supports cover the whole Z/b and share Q-S, so the support bipartite graph is connected. The kernel dimension is (b+h+k-2)-(b+k-1)=h-1. Crucially, there is NO carry term depending on u>w, unlike the earlier cyclic group Z/(hb) construction. The two factors of G are used directly, whether coprime or not.

## 3. Perturbation and the forest quotient

For a target block (w,Q) and residue i, take the left functional lambda_i equal to the sum of x-free rows of residue i minus the sum of z-free rows of residue w-i. It annihilates the unperturbed block. Put Y={v in C^h:sum v_i=0}, let R e_i=e_(i+1) cyclically, and D_i=e_i-e_(i+1).

Perturb only the y factors by multiplying y_j(l,t) by

    1+epsilon [sum_(p=1)^L eta_j^(p) chi_(pq,0)(l,t)
                 +delta eta_j^(L+1) chi_(-1,0)(l,t)].

For p choose cyclic differences eta_j^(p)-eta_(j-1)^(p)=b*j^p-sum_(v=0)^(b-1)v^p, using actual representatives j=0,...,b-1. They sum to zero, so eta exists. The unperturbed dual Jacobian varies linearly with epsilon, since only y changes. For a source kernel flow F in block (w,Q), a mode of shift (s,0) contributes in target (w+s,Q) to the lambda values precisely

    (I-R^s)W,    W_u=b sum_j j^p F_u(j) for 0<=u<k,
    W_u=0 for u>=k.

Indeed the two columns' derivative coefficients differ by eta_j-eta_(j-1); the x-free label remains u and the negative z-free lambda label becomes u+s. Group sum zero cancels the constant in the cyclic differences. Column sum zero implies W in Y. The active W-space has basis D_0,...,D_(q-1).

For the first L shifts s=pq, the directions D_i-D_(i+pq), 0<=i<q, are independent. In their coefficient space the edges i -> (i+pq) mod h form a forest: the first L-1 shifts attach new leaves to the q base vertices; the last attaches the remaining d leaves for i<d and connects i to i-d for i>=d. Thus the forest has d components labeled by i mod d on base vertices. The only relation among all D_i is their total sum zero, and the constant coefficient vector does not belong to the sum-zero coefficient subspace except at zero. This proves independence of all h-d first-stage directions in Y. At each target, each mode has a unique source block; its direction subspace is independent of the other modes. Therefore the kernel of the total first-stage projected derivative A1 is precisely the flow family with every moment of degrees 0,...,L zero separately for each u.

Define Q_f:Y -> {v in C^d:sum v=0} by expressing a vector in the D_i with uniquely sum-zero coefficients and summing these coefficients in each component of the forest. It annihilates all first-stage directions and has exactly their span as kernel. The component labels of i<q are i mod d, and the component of h-1 has label d-1. For an active W in Y, write W=sum_(i=0)^(q-1) alpha_i D_i, where alpha_i=sum_(u=0)^i W_u. The coefficient vector (I-shift^(-1))alpha has sum zero. Telescoping with E_i=e_(i mod d), E_-1=e_(d-1), gives

    Q_f((I-R^(-1))W) = -sum_(u=0)^(k-1) W_u e_((u-1) mod d).

This is an identity for every d, not a divisibility assumption on d.

## 4. Residual flows become tree equations

Take a flow in ker A1. Every private position Q-T_i occurs in exactly one group u (the k active colors are distinct modulo k), so its coefficient is zero by the column-sum constraint. Each remaining F_u is supported on Q-S together with the one label position Q-p_(P((w-u) mod k)). These are L+2 distinct j values. The moments 0,...,L vanish. Their Vandermonde matrix has rank L+1, and the degree L+1 moment W_u/b uniquely determines F_u. In the one-dimensional kernel, the value at the label position is nonzero for a nonzero vector (otherwise a square Vandermonde matrix on Q-S forces zero).

For groups with the same label, their supports and moment equations are identical, so their flows are fixed multiples of the SAME normalized vector, with scalar W_u. The column sum at the shared label position therefore implies

    sum_{u:P((w-u) mod k)=p} W_u=0 for each p.

Conversely these equations suffice for all remaining column sums. The residual W-space has dimension k-m=d-1.

The projected last mode s=-1 adds exactly the residue equations sum_{u:u mod d=i} W_u=0, by the quotient identity in section 3. These two types of sum equations are the vertex equations on the tree of section 1, with edge variables W_u. Every leaf equation kills its sole incident edge. Removing leaves successively kills all edges. Thus the last mode projected by Q_f is injective on the first-stage residual flows. This holds for every source weight, independently of its second coordinate Q, and its shift is a bijection of all weights.

## 5. From projected derivatives to the original Jacobian

Use the following elementary rank-perturbation lemma: if T0,T1:X->Z are linear, and the map ker T0 -> Z/im T0 induced by T1 is injective, then T0+t*T1 has full column rank over C(t). Otherwise take a nonzero rational-function kernel vector, expand in Laurent series, and normalize its first nonzero coefficient to degree zero; its constant and linear coefficients give T0 v0=0 and T0 v1+T1 v0=0 with v0 nonzero, a contradiction. Full column rank therefore occurs at some complex t.

On the original block-kernel space K, take T0=A1, T1=A2 (last mode). The blockwise Q_f annihilates im A1, and Q_f A2 is injective on ker A1 by section 4 and the bijective shift. The lemma supplies a delta for which A1+delta A2 is injective. Since all lambda annihilate the unperturbed M(0), this proves that the first variation of M, projected into its cokernel, is injective on ker M(0). Apply the same lemma a second time with parameter epsilon to M(0) and its first variation. Some epsilon gives full column rank of the original dual Jacobian. By dominance of the polynomial rank-one sum map in characteristic zero, grank<=r. The parameter count lower bound gives equality. This is a full mathematical proof of the stated restricted family; it uses neither finite extrapolation nor the Friedland conjecture as a hypothesis.

## 6. Limits, checks, and provenance

This construction still fixes r=hb, c=(h/k)(a+b-2), h divisible by k. Arbitrary expected rank and arbitrary dimensions are NOT covered. In particular for d=2 and odd k, this exact partition criterion is impossible: there is one pair of equal labels and all other labels are singletons. For connectivity the two equal labels must meet opposite parities for every rotation. Their two possible positional separations are ell and k-ell, one of which is even, so some rotation fails. This is an obstruction to THIS criterion, not to full rank, other Fourier constructions, or the conjecture. Remaining cases need another arrangement of supports, modes, or group action. For a>b in the smaller computational examples, no ordered-format claim is made.

Exact executed tests: NumPy modular Gaussian elimination GF1009/1013; 800 partition cases, 70,981 rotations; 40 format/prime pairs, 4,044 flow weights. Eight completed coupled global matrices (delta=1, second weight Q=0), with 154 source blocks of the ACTUAL Fourier incidence and first-derivative matrices: k,h,b=(4,8,6),(6,24,8),(7,21,9),(8,24,10), each in both fields. The output shows respective full ranks 56,552,420,552. The larger remaining global tests (k,h)=(7,35) were interrupted at the command time limit; not counted as passes. The default script attempts those as well; verification.log is an honest successful prefix, not a complete ALL_ACCEPTED run. No new full untransformed Jacobian certificate, Lean kernel acceptance, or official PR claimed. Reused modular.py exact elimination and forest projection routines from the preceding remainder verifier. All finite checks are auxiliary to sections 1-5.

Previous local results: FOURIER-REMAINDER-20261202; FOURIER-MULTI-ACTIVE-20261202. Sources for original conjecture and rank context: Friedland arXiv:0805.3777 Conjecture 5.1; Abo–Ottaviani–Peterson arXiv:math/0607191; FormalConjectures TensorRank.isGenericRank_of_le_critical. These are not asserted as the source of the new construction. Literature novelty not established. Shared ledger read at the start failed HTTP 429; latest remote state and synchronization remain to be checked. This is not an official proof submission.
