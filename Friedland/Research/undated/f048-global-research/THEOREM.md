# F-048-global — Mixed-direction repair of paired odd deficits

2026-12-02 JST. Mathematical proof (M), exact finite regressions (C), no Lean acceptance. The original Friedland conjecture remains open. No claim of priority over literature or of new cases relative to all preceding proofs. This extends F046/F047's one-axis specialization directly, without assuming F031/F034/F038 marked-rank theorems.

## 1. Polynomial leading-row model

Let a,b,c be positive dimensions, r terms, and m_g the sizes of a partition of the term labels into c groups I_g, with 0<=m_g<=min(a,b). Write s=a+b-2 and d=ab-r. The actual annihilator of the Jacobian of sum_i x_i tensor y_i tensor z_i consists of trilinear forms H satisfying

    H(x_i,y_i,-)=H(x_i,-,z_i)=H(-,y_i,z_i)=0.

Use a rooted binary tree in each nonempty group g; assign each internal node a vector v that is either e_h or e_h+e_k, with h,k different from g. Give its root depth 1 and define

    z_i(eps)=e_g+sum_{v an ancestor of i, i in its right child} eps^depth(v) v.

The first nonzero coefficient of z_i-z_j for leaves i,j in a common group is +/- the vector at their lowest common ancestor. Subtract H(x_i,y_j,z_i)-H(x_i,y_j,z_j), and divide by the first nonzero signed power of eps. This is a linear combination over C(eps) of actual annihilator rows, polynomial after division. Its value at eps=0 is H(x_i,y_j,v). Use both ordered pairs. Append these polynomial rows to the original annihilator matrix; rank over C(eps) is unchanged. At eps=0 the original rows give the following separate conditions on the matrices H_h=H(-,-,e_h):

* all r scalar evaluations H_h(x_i,y_i)=0;
* for every i in I_h, H_h(x_i,-)=H_h(-,y_i)=0.

A node with vector e_h adds pure ordered cross evaluations in slice h. A node with vector e_h+e_k adds evaluations of H_h+H_k, not two separate pure conditions. In this note each mixed node is a cherry (two leaves), and mixed nodes pair disjoint target indices: each paired target occurs in exactly one mixed node. Pure nodes can be arbitrary, and different groups' coefficients use the same x_i,y_i variables.

For generic own factors, slice h becomes a bilinear form on quotients of dimensions u_h=a-m_h,v_h=b-m_h. Its signed initial deficit is

    D_h=(a-m_h)(b-m_h)-(r-m_h)
       =d-m_h*s+m_h(m_h-1).

The signed number D_h may be negative. A pure transfer count means the number of ORDERED cross evaluations, not unordered pairs.

## 2. Algebraic paired-deficit lemma

Consider distinct paired targets h,k with mixed cherry (i,j) belonging to a source g not equal to h or k. Suppose both targets receive exactly D_h-1 and D_k-1 pure ordered evaluations, respectively, so D_h,D_k are positive odd integers. Let t be a label not in either own group and not in any group sending a pure or mixed evaluation to these targets. Temporarily remove the scalar evaluation at t from BOTH targets. For this pair, the other factor variables are fixed at generic values. Let W_h,W_k be the two spaces of bilinear forms satisfying all respective pure conditions, own-group annihilations, and r-1 scalar conditions. Assume:

1. dim W_h=dim W_k=2.
2. The two cross evaluations E(M)=(M(x_i,y_j),M(x_j,y_i)) restrict to isomorphisms W_h -> C^2 and W_k -> C^2.
3. W_h != W_k.
4. r>=a+b, and the r-1 other x- and y-factor families are full spark (every set of at most the corresponding dimension is independent).

Then after choosing x_t,y_t in a nonempty rank-open set and restoring its scalar evaluations, the two mixed equations and all pure equations force H_h=H_k=0.

Proof: the remaining r-1 scalar evaluations rule out every nonzero rank-one bilinear form: M=uv^T would require each of the labels to be in the zero set of u(x_l) or v(y_l), at most (a-1)+(b-1) labels by full spark, whereas r-1>=a+b-1. Thus all nonzero elements of W_h,W_k have rank at least 2. The associated polynomials in independent variables X in C^a,Y in C^b are irreducible in C[X,Y]. Indeed a nontrivial factorization of a polynomial of bidegree (1,1), homogeneous in each set, must be a product of two linear forms in separate variable sets, exactly the rank-one case.

Normalize the bases P_h,Q_h and P_k,Q_k using E(P)=(1,0), E(Q)=(0,1). The two mixed equations say H_h=A P_h+B Q_h and H_k=-A P_k-B Q_k. The restored scalar evaluations give a 2-by-2 homogeneous linear system on A,B with determinant

    Delta(X,Y)=P_h(X,Y) Q_k(X,Y)-Q_h(X,Y) P_k(X,Y).

If Delta=0 as a polynomial, irreducibility and the fact that P_h,Q_h are independent imply P_h divides P_k in the polynomial UFD. They have the same bidegree, so P_k=lambda P_h and Q_k=lambda Q_h. Normalization implies lambda=1, contradicting W_h != W_k. Hence Delta is nonzero, and a nonempty open set of choices of x_t,y_t gives A=B=0. This is an existence proof over C, not a genericity assumption about independent artificial cross coefficients.

## 3. Coordinate-box sufficient condition for all pairs simultaneously

The following conditions imply the hypotheses in section 2 and full spanning of the original r-term tangent, given an actual tree routing as in section 1.

For each target h, let incoming(h) be the set of source groups sending it a pure evaluation or participating in its mixed cherry. It excludes h. In its u_h-by-v_h quotient choose mutually disjoint rectangular coordinate boxes of size m_g-by-m_g for every g in incoming(h). For a paired target, require that all those boxes avoid one common column (the guard column). For every unpaired target require at least max(0,D_h) pure ordered evaluations; a target with u_h*v_h=0 needs none. For each paired target require exactly D_h-1 pure ordered evaluations. For each pair h,k assume:

* some label t is in neither own group and in none of the two incoming sets;
* at least one of k not in incoming(h), h not in incoming(k) holds;
* r>=a+b.

Proof for a paired target: specialize its own group to distinct first/second coordinate vectors and work in the quotient. Specialize every incoming group's projected factors to distinct row/column coordinate vectors of its box. The diagonal scalar evaluations, all its designated pure cross evaluations, and (in the mixed-source box) the two reserved cross cells (i,j),(j,i) are distinct. Since the boxes are disjoint, all these specified cells are distinct across incoming groups. The number of constraints after removing t, including all pure rows, is exactly u_h*v_h-2. Assign every remaining ordinary scalar label to an unused cell other than the two reserved cross cells. Counts agree, so the remaining space is exactly the span of those two cell forms, and their cross evaluation map is invertible. This gives a nonzero minor for dim=2 and E invertible. It uses no artificial independence of factors.

To prove the spaces differ, orient h,k so that k not in incoming(h). Pick an ordinary label w in I_k (it is not t). In the preceding coordinate specialization for h, assign its projected first factor to the row of the reserved cell (i,j), and its projected second factor to the guard column. This is an unused scalar cell outside all boxes and different from either reserved cell. The remaining ordinary scalar labels still fill all the other available cells. Thus the form supported on (i,j) lies in W_h and does not annihilate x_w on its first axis. Every element of W_k, on the other hand, annihilates x_w by definition. The statement that the h system gains rank when adding an x_w evaluation is a nonzero-minor open condition in the common factors other than t, because the h system has dimension exactly 2 on its maximal-rank locus. We proved a witness for it. Intersect it with the two open conditions dim W=2/E isomorphism and the full-spark conditions: all are nonempty Zariski opens in the same affine space of factors other than t. Their intersection is nonempty. This proves W_h!=W_k on that intersection, without requiring the two separate coordinate specializations to agree.

Now apply section 2 and choose x_t,y_t to complete the pair system. A nonzero maximal minor of the coupled pair system is a polynomial in ALL common x,y factors. The construction shows it is not identically zero. For an unpaired target, its box specialization and ordinary scalars give a full rank minor, by covering the remaining cells with the scalar labels until all cells are filled (extra labels do not harm rank). All these pair and unpaired conditions have simultaneously a nonempty open set, by taking the product of their nonzero minors. The removed scalar t need not be the same for different pairs, and its factor variables in different pair arguments are not assigned independently in the final witness. The augmented limit matrix at eps=0 is full column rank as a map on all H, since pairs are disjoint and unpaired slices span. A corresponding minor is a nonzero polynomial in eps. Hence the genuine original Jacobian has full row rank over C(eps) and at some nonzero rational eps with suitable rational x,y. Therefore grank_C(a,b,c)<=r; equality when r is the dimension-count ceiling.

This is a general mixed-pair repair theorem. It does not require the earlier local marked maximal-rank formulas. It does NOT assert the routing or box conditions always exist.

## 4. All-M perfect parity family

More general sufficient arithmetic conditions: let M>=3, a,b>=M, s=a+b-2 even, L>=3, and suppose

    ab=(Ms-1)(L+1),  c=sL,  r=(Ms-1)L,
    floor((a-(M-1))/M)*floor((b-M)/M)>=s/2+1,
    floor((a-M)/M)*floor((b-M-1)/M)>=2.

Assume also s>=4 and r>=a+b (automatic for the explicit parameters below). These conditions yield full original tangent at r, hence equality with expected rank because r(s+c)=abc.

Use L groups of size m=M-1 (small) and T=(s-1)L groups of size M (large), total c and r labels. Let S=m(m-1)/2,U=M(M-1)/2. Since d=Ms-1, the signed deficits are positive odd integers

    D_small=2S+s-1,   D_large=2U-1.

Pair all c target indices arbitrarily. Choose c/2 distinct large source groups, possible since T>=c/2. Match the chosen sources bijectively to target pairs with neither target equal to the source. Hall holds: a single pair excludes at most 2 sources; for >=2 distinct target pairs the union of allowed sources is all chosen sources since pairs are disjoint. Here c/2>=3. This can be done constructively by exchanging any self-conflicting assignment with a suitable other source. Send exactly the final cherry of each chosen large source to e_h+e_k for its matched pair. In a large group's caterpillar tree, send every other cut to the next large group in one cyclic order; this contributes U-1 unordered pure pairs per large target. The remaining T-c/2=L(s/2-1) large sources send their final cherry to small targets, assigning s/2-1 such sources to each small target. Every small source sends all S pairs to the next small group in a cyclic order. Thus each small target receives S+s/2-1 pure pairs, each large receives U-1 pure pairs, and every target receives one mixed cherry. The pure ordered counts are exactly D_h-1. All directions are realized by the actual hierarchy (all cuts except the cherry may share a direction). No self destination.

Small targets have at most s/2+1 distinct incoming groups, and large targets at most two. The assumed box capacity allows boxes of side M (use a subbox for smaller sources) in the quotient leaving a guard column. The cycles have length >=3 (L>=3 and T>=3). Between paired small targets or paired large targets, at most one direction of pure transfer exists; between small and large, no small source sends to a large target. The mixed source is not either target. So the required one-way absence always holds. The union of the own groups and incoming groups of any pair has at most s+4 indices; since c=sL>s+4, there is an ordinary label outside it. All paired-deficit hypotheses are fulfilled. Section 3 proves full rank.

In particular for all M>=3 and t>=M, take

    a=(4M+2)t, b=(4M+2)(2Mt-1), L=4t-1,
    s=a+b-2, c=sL, r=(Ms-1)L.

The identity ab=(Ms-1)4t follows by expanding Ms-1=(2M+1)^2(2Mt-1). All three axes are even, r odd. a<=b<=c since 2Mt-1>=t and s>=b, L>=3; r>=c and r<=(a-1)(b-1) since d=Ms-1>=s+1. Thus ordered critical, perfect, r is exactly the expected ceiling. For the small-target capacity the row factor is at least 4t-1>=3t and the column factor at least (8M+4)t-6>=8Mt (t>=M>=3). Their product is >=24Mt^2>=24M^2t>=(2M+1)^2t>=s/2+1. The large capacity is similarly at least two. For M=3 and every t>=1, a=14t,b=84t-14: small capacity is at least 4t*22t>=49t-7=s/2+1; large capacity at least 2. Thus M=3 works for all t>=1 as well. We obtain

    grank_C(a,b,c)=r

for the entire family. In all these cases D_h is odd in every orientation of a pure-direction allocation within the size bounds, so the F047 pure-only dimension certificate cannot cover any of them. This is an escape from that proof method, not an assertion that all earlier literature or other project methods failed.

## 5. Remaining structural obstruction (not a rank counterexample)

At a coordinate grouping with m_h<=min(a,b), the initial dual dimension is at least sum_h max(0,D_h), with equality for generic factors by the independent scalar evaluations on each quotient. Each unordered pair in a group gives at most two additional leading-row equations, even if the leading vector is mixed. At a perfect format sum_h D_h=sum_h m_h(m_h-1). Consequently if any D_h<0, the entire first leading-row certificate (pure or mixed) cannot prove full rank: the initial corank is strictly larger than the total number of extra ordered-pair rows. This does not exclude further higher-order row combinations or a different initial configuration. In particular, for the F047 example a=b=n=6k,c=2n^2/3-2n+2,r=3c/2, a split of the long axis into c groups has average 1.5; some m_h>=2. D(2)=3-n<0 and D(m) is nonincreasing for 2<=m<=n, so any such long-axis grouping fails this particular certificate. (Other approaches can handle that family.) The current repair addresses odd POSITIVE deficits, not arbitrary overcoverage, box obstructions, small r<a+b or all ratios. The original conjecture is still unresolved.

## 6. Actual verification and reproducibility

Run `python verify_F048.py`, `python verify_F048.py --large`, `python verify_general.py`. NumPy 2.3.5, Numba 0.65.1, exact integer RREF (no floating point rank). All three runs completed, logs included.

* M=3 arithmetic for t=1..1000; general M=3..100, t=M..M+99, 9800 further exact checks (some overlap). Full sparse routing certificates for M=3,t=1..4 (123,630,1529,2820 mixed pairs). Includes guard boxes, spare-label and one-way absence checks. These are regressions to the all-integer proof, not an extrapolation.
* Actual 7x7x11,r24 construction: 9 small doubles, 2 large triples. Three paired target sets (0,1),(2,3),(4,5). Roots of sources 9,10 to targets 6,7; bottom cherries of 9,10,8 mixed to these three pairs; sources 0..5 send their pairs along a six-cycle, 6,7 send to 8. All unpaired targets have enough pure conditions. At GF1009 and GF1013 each of the three paired residual systems has dimensions 2+2 and coupled rank4 after restoring scalar evaluations. Whole augmented limit has rank539/539 and actual unmodified original J at eps=1 rank539/539, 30 cross-column identities in each field. These are finite exact complex witnesses by integer minors; 7x7x11 is not claimed new relative to literature.
* For the perfect 14x70x246,r735 member, three representative target-pair types (small-small, small-large, large-large) in the 123-pair routing were checked over each field. Six pair systems rank4/4. NOT a direct full 241080-row Jacobian calculation or full-limit calculation in this example; the paper proof handles all pairs simultaneously.
* Further 14 pair-system checks, marked counts m=2..8 in both fields, with mixed source size m+1 and quotient a=b=2m+3; every reduced pair rank4/4, first sample. These are checks of paired systems, NOT full original three-axis rank computations.
* No new Lean/lake execution (executables not found). No official PR alteration. At start remote ledger d6bac8030da410236b0091e0a628bbf38bf0d717 and index 602feec7c07e8b37e54e7d7f60c03596e4546a6a were retrieved, both ending at F045. F047 note read returned 429. Local F047 note and prior conversation used as the starting point. Restore F046/F047 records before/with this entry, while distinguishing unknown remote writes.

Sources for target (not attribution of the above proofs): Friedland, Linear Algebra Appl. 436 (2012) 478–497, arXiv:0805.3777, Conjecture 5.1; https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ . The target is listed as research open.
