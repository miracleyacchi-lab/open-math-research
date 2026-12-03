# Open receiver-wise routing of the full surplus

2026-12-03 JST. Continuation of FLAG-TRANSFER and ROUTED-SURPLUS. This is a mathematical theorem with exact finite-field regression and uncompiled Lean helper candidates, NOT a proof of the entire Friedland conjecture. No GitHub communication. The new contribution here is a receiver-wise rank theorem for the *generic suffix quotients*, including non-gauge surplus, with independence required on only one marked axis. It does not require a closed block containing all donors and recipients.

## 1. Setup and the general suffix transfer

Let A=C^a, B=C^b, a,b>=3, and 1<=r<=ab-a-b+2. Let s=a+b-2, D=ab-r. Use r generic pairs (x_i,y_i) and define V⊂(A⊗B)* by the r scalar pair evaluations, N_i⊂V by annihilating x_i⊗B and A⊗y_i. For a set I of j<=min(a,b) labels let W_I=intersection N_i. Put Q(j)=(a-j)(b-j)-(r-j), δ(j)=max(0,Q(j)), e(j)=max(0,-Q(j)). Then dim V=D, dim(V/N_i)=s, dim W_I=δ(j). Indeed, after quotienting the marked row and column spaces, the remaining r-j rank-one evaluation functionals are independent up to the ambient dimension (coordinate pairs suffice to witness a nonzero minor). These statements are simultaneous generic statements for any finite family of label sets.

Partition the r labels into c nonempty groups g of size m_g<=min(a,b), in a specified order. Write W_g for the intersection for the whole group and δ0=sum_g δ(m_g). Start with z_i=e_g in the third factor. The dual tangent kernel is the direct sum of W_g after the third-direction equations have restricted every slice to V. For label i_j (zero-based j) in group g, put R_j={i_(j+1),...,i_(m_g-1)} and S_j=R_j union {i_j}. Define

    E_(g,j): V -> V/(N_i_j+W_R_j),
    B_(g,j)=s+δ(m_g-j)-δ(m_g-j-1)
            =2(m_g-j-1)+e(m_g-j)-e(m_g-j-1).

The last bin has B=0. The sum of B is m_g*s-D+δ(m_g), the full left relation dimension of the stacked U_i:V->V/N_i for this group. The equality of the two B formulas follows from Q(t)=D-st+t(t-1) and δ(t)=Q(t)+e(t).

A label bin can be assigned to any other group h, or left unused. Let T_h:W_h->direct sum of the assigned quotient spaces E_(g,j) be their direct sum. The suffix relation filtration proves

    corank_generic J <= δ0 - sum_h rank T_h.                 (1)

For completeness: left relations on the suffix S_j restrict to its first block; the kernel of restriction is exactly the relations supported on R_j. Their image is the dual of V/(N_i_j+W_R_j), by testing whether (U_i_j H,0,...) lies in the image of the stacked suffix map. Extend a basis of the relations on R_j to one on S_j at each step. Perturb z_i_j by ε τ^j e_h (or zero if unused); scale the B_(g,j) new relation rows by τ^(-j), and specialize τ=0 in the projected first variation. Rows from earlier labels were absent and all later-label contributions vanish. The limit is exactly the direct sum of T_h. Nonzero minors persist for generic τ≠0. In the full reduced dual map, eliminate an invertible initial pivot; the first-order coefficient of its Schur complement is this left/right projected derivative. Thus its rank is a lower bound on generic rank increase. This proves (1). Full dual rank gives a surjective differential and hence a dominant rank-one-sum parametrization over C; its constructible image contains a nonempty Zariski open subset. In particular the expected parameter-count ceiling is the generic rank if (1) gives zero there. No use of an arbitrary generic subspace in place of the actual N_i.

## 2. New open-routing theorem (all integer r)

Fix one positive-deficit receiver h of size n. For every source g with at least one bin assigned to h, keep only its suffix starting at the earliest assigned bin, of size u_g (thus u_g>=2). Denote by J_g the bins within that suffix assigned to h. All these suffixes and h are disjoint label sets. Define

    M=n+sum_g u_g,       C=b-M,
    L=sum_g e(u_g),      u=max_g u_g,
    P=min(a-u, floor((a-n)/2)),
    B_h=sum_g sum_(j in J_g) [2(u_g-j-1)+e(u_g-j)-e(u_g-j-1)].

Suppose

    a-n>=u, M<=min(b,r), L<=r-M,
    e(u_g)<=C for every source g, and L<=P*C.                (2)

The case C=0 forces L=0. Then for generic actual rank-one pairs,

    rank T_h = min(δ(n),B_h).                              (3)

The same holds with a,b interchanged. No restriction M<=a, no global coordinate independence, no closed-cluster restriction and no integrality of r/c. Apply the local criterion separately to each receiver (possibly interchanging axes), using the same original global assignment of bins. If every receiver satisfies its local hypotheses and has B_h>=δ(m_h), then the original tangent matrix is full rank; for arbitrary partial coverage use (1). It suffices to certify each receiver independently. Different specialization witnesses are allowed, NOT different actual global point pairs. Nonempty open subsets of the irreducible common space of all r pairs intersect.

### 2.1 Construct the receiver-specific witness

For this receiver only, put the M marked y vectors at distinct coordinate columns, leaving C unmarked columns. The M marked x vectors are independent *variables in A*, not required to be a linearly independent family. Let E=e(u_g) for each source. For every bin j in a source suffix of size u_g, prescribe e(u_g-j)-e(u_g-j-1) mask rows, pairing label i_j with its last label i_(u_g-1). The increments are nonnegative, since Q decreases on [0,u_g] and e increases there; e(1)=0 from D>=s. The count telescopes to E. For one source place each of its E masks in a distinct unmarked column. We can arrange all sources so that at most P masks occupy any column: concatenate the lists of masks from the sources, and assign successive positions cyclically to C columns. E<=C prevents repeated columns in a source; the maximum occupancy is ceil(L/C)<=P. If L=0 no assignment is needed. This is just an integer construction, not an assumption of generic independence.

For a mask of pair i,k in column v, use one extra actual rank-one pair (x_i+x_k,f_v). There are L such pairs, outside the M involved labels, so L<=r-M makes this legal. Use all remaining r-M-L pairs as independent generic variables. Other labels belong to other global groups but their points may be specialized freely for this local witness; their receiver conditions will be certified separately.

### 2.2 Every relevant suffix has its correct generic kernel dimension

For any relevant suffix S of size t, project both axes by the spans of its marked vectors. For the receiver h take S=h instead. The projected y vectors of marks outside S are distinct coordinate columns. In a mask column, after deleting marked labels in S, a mask vector is zero iff both endpoints are deleted, and otherwise is a nonzero vector supported on its one or two remaining labels in the free label-coordinate space C^(M-|S|). Distinct masks in that column come from disjoint source groups, so the nonzero vectors have disjoint supports. Their images under the generic x map, modulo the x vectors in S, are independent whenever their number<=a-|S|. This holds by P<=a-u for source suffixes and 2P<=a-n for h. Precisely, the vectors in S together with the nonzero disjoint-support representatives are independent in C^M, and a general linear map C^M->A carries their span injectively when its dimension<=a. Finitely many such conditions hold simultaneously. For each marked column outside S its own projected x vector is nonzero, by the same argument. Different y columns are independent, hence all visible fixed scalar evaluation rows are independent on the quotient matrix space.

By construction exactly e(t) mask rows have both endpoints in a source suffix of length t: sum the increments over its bins. For h no mask vanishes because sources are disjoint from h; also e(n)=0 since δ(n)>0. Thus the number of visible fixed rows is M-t+L-e(t). The r-M-L unrestricted pairs can extend these rows to rank min((a-t)(b-t), r-t-e(t))=r-t-e(t). To witness each extension use coordinate rank-one evaluations in the quotient extending the previous independent row space; all such nonzero-minor open sets in the free pair variables intersect. It follows that dim W_S=δ(t) at this witness, including the empty suffix (dim V=D) and the receiver. The empty-suffix argument uses the same disjoint-support masks; e(0)=0. Each one-point N_i also has its correct dimension if needed, either directly for its singleton suffix or by the generic dimension formula with the same fixed rows; no mask has both endpoints in a singleton. Individual literal contraction rows may contain their ordinary trivial relations; quotient ranks are what matter.

### 2.3 Lower bound for the *actual* quotient conditions

If H∈W_h is annihilated by E_(g,j), there exists G∈W_R_j with H-G∈N_i_j. For each later label k∈R_j this implies H(x_i_j,y_k)=H(x_k,y_i_j)=0, since G annihilates those rows/columns. If a mask pairs i_j with the last label k in this suffix at v, the ordinary scalar evaluation gives G(x_i_j+x_k,f_v)=0 (G∈V), and G annihilates x_k. Hence G(x_i_j,f_v)=0. Since H-G∈N_i_j, we also get H(x_i_j,f_v)=0. These are actual necessary constraints of the suffix quotient, including the e-increment mask evaluations. No arbitrary replacement of relation functionals by independent variables is made.

In the receiver quotient by its n row and column factors, the marked source column associated to label k sees at most u_g independent x vectors: its diagonal and the extra cross evaluations at that column. By a-n>=u, they are independent for generic marked x's. A mask column has at most P disjoint pairs from distinct source groups. Its ordinary sum evaluations together with any selected single-endpoint extra evaluations have independent coefficient vectors: each pair has either its sum alone or its sum and one endpoint. Their total number is <=2P<=a-n, so their images in the receiver's row quotient are independent. All columns are independent, hence the B_h extra evaluations and all visible fixed ordinary evaluations are independent before adding the unrestricted pairs. Extend by the unrestricted pair variables, now simultaneously for the ordinary and augmented rows. On W_h the extra evaluation rank is exactly min(δ(n),B_h). Because each extra evaluation is forced by the relevant E map, rank T_h is at least this value. Its rank is at most this value whenever the suffix dimensions equal their generic values, since the sum of their quotient dimensions is B_h.

### 2.4 Lift from the special witness to the global generic configuration

One can avoid any informal assertion about continuity of varying quotient bases: express the simultaneous constraints in full ab-dimensional form coordinates, with unknown H and one auxiliary G_j for each assigned bin. Require H∈W_h, G_j∈W_R_j, H-G_j∈N_i_j. This is a polynomial matrix in the factors. Its projection to H has image ker T_h, and the kernel of that projection is the direct sum of W_S_j. At the constructed witness the latter dimensions have exactly their generic values by section 2.2. Therefore a rank lower bound at the witness implies the generic rank lower bound after subtracting precisely the same auxiliary ambiguity. This proves (3). For all receivers simultaneously, the respective rank conditions contain nonempty Zariski-open sets of the full affine space of r pairs. Their finite intersection is nonempty. The suffix basis for each sender is now taken at this SAME generic global configuration, so (1) adds the receiver-wise gains without any independent-block assumption. This is the crucial distinction from the previous closed-cluster masking theorem.

## 3. General perfect-band application with an arbitrarily large number of donors

Let integers m,k>=1, a>=2m+2, and p=(k+1)m+k, s=a+b-2. Suppose p divides ab, k+1 divides s; put u=s/(k+1), L=ab/p-u, r=pL, c=(k+1)L. Assume a<=b<=c<=(a-1)(b-1), L>=2, u>=m(m+1). These are perfect formats: D=p*u, rs=cD. There are L small groups of size m and kL big groups of size m+1. Their deficits/surplus are

    δ(m)=ku+m(m-1), e(m)=0;
    δ(m+1)=0, e(m+1)=u-m(m+1), κ(m+1)=u.

Send all bins of each big group to one small group, k distinct big groups per small receiver. For m>=2 send all bins of each small group to the next small group cyclically; for m=1 there are no such bins. Each receiver gets exactly ku+m(m-1) rows. In its local witness M<=M0=2m+k(m+1), with M=M0 for m>=2 (and one fewer mark when m=1). The maximum source size is m+1. By a>=2m+2, a-m>=m+2, P>=1. Consequently the simple additional condition

    b>=M0+k*(u-m(m+1))                                  (4)

is sufficient for all of (2) (r>=b in the ordered range). In fact (2)'s shared channel budget can weaken (4). Hence grank_C(a,b,c)=r by the open-routing theorem. This is an all-parameter family with arbitrary k, m, and a subject to these conditions, not just r/c integral. The receiver-specific specialization needs only independence on the longer axis, even when p>a, and cyclic small-group links need not respect any closed-cluster budget. This is not an assertion that all perfect formats have such a ratio or admit such an assignment.

For each fixed m,k,a>=2m+2 the congruences are met by infinitely many b (choose b divisible by p and b≡2-a mod k+1; gcd(p,k+1)=1). For sufficiently large b on this progression, (4) holds because its right-hand side grows at rate k/(k+1)<1; u>=m(m+1), L>=2, and ordered critical conditions hold since c=ab/(m+k/(k+1))-s and a>2(m+k/(k+1)). Thus arbitrarily large p>a are admitted by the new method.

### 3.1 Explicit formerly obstructed family

For all integers t>=1, let

    (a,b,c;r)=(7,11+44t,12+68t;33+187t).

Take m=2,k=3,p=11,u=4+11t,L=3+17t. Then Q(2)=14+33t, Q(3)=2-11t, e(3)=11t-2, M0=13, C=b-13=44t-2. At each double receiver use three triples and the preceding double, requiring three mask sets of size 11t-2. Their total 33t-6<=C and <=r-13, p_row=a-2=5>=3. The budget equals 3*(11t+4)+2=33t+14 exactly. All hypotheses hold for t>=1. The t=0 format (7,11,12;r33) is covered by the earlier FLAG-TRANSFER theorem, not by this particular coordinate witness (b=11<13, triple deficits positive).

Thus the whole unbounded obstruction family identified in ROUTED-SURPLUS is covered by combining this new open theorem and the earlier t=0 construction. Its numerator p=11>7 proves it is impossible to cover by closed clusters restricted to <=7 marks, even allowing higher internal perturbations. This does not claim these generic ranks were previously unknown; nor does it eliminate all closed-budget-obstructed formats. It establishes an explicit constructive method that crosses the prior proof-strategy limitation.

## 4. Limits and formalization status

This theorem still requires a receiver-wise assignment satisfying (2), in particular the suffix labels must fit in one marked axis, and the unsplit suffix-bin capacities may not match all receiver deficits. It is not a general cancellation theorem for arbitrary mixed receiver matrices. Fully balanced formats may have even bins and odd deficits; the present separated limit cannot handle all of them. The theorem does NOT prove existence of a successful assignment for every (a,b,c,r), and it does not disprove Friedland. It is independent of the previously unverified geometric claims in the mixed-receiver notes.

The actual original conjecture is Friedland, On the generic and typical ranks of 3-tensors, arXiv:0805.3777 (2012 publication), Conjecture 5.1. The tangent-space method relates to Abo–Ottaviani–Peterson, Induction for secant varieties of Segre varieties, arXiv:math/0607191. Prior local sources: FRIEDLAND_FLAG_TRANSFER_20261203.zip and FRIEDLAND_ROUTED_SURPLUS_20261203.zip. No new online literature check, no novelty assertion relative to all published work. No GitHub communication.

OpenRouting.lean is a candidate helper file for the actual compatibility equation, nonzero products, and exact global budget/family identities, not the generic-minor proof or the official conjecture. This runtime has no Lean/lake. See check_lean.sh and lean.log for actual environment result. No kernel acceptance claimed. The existing formal statement and one-file submission rules require the actual parent declarations in the user's pinned local project; the helper file is deliberately not misrepresented as an official submission.

## 5. Executed exact validation

`verify.py` completed 16 local configurations (8 parameter configurations at each of GF(1009), GF(1013)), with 160 suffix-kernel dimension checks and exact ranks of the actual quotient maps. This includes masks sharing columns, receiver-specific witnesses with M>a, and partial selections of source bins. `verify.py --global` completed eight format/prime combinations, 70 receiver blocks in total, all projected derivatives injective. The four formats are (4,10,12;r20), (5,21,32;r60), (7,16,21;r56), and (7,55,80;r220). The last has 20 double receivers and 60 triple donors, δ0=940, full derivative rank 940 at both primes, implying total Jacobian rank 30,800. These large cases are verified through exact projected derivative matrices, not dense original Jacobian elimination. In (5,21,32;r60), the receiver-specific construction has M=15>a=5, C=6 and L=7, so one mask per column would fail; sharing columns with capacity P=2 works. The projected rank is 84/84 at both primes. `verify.py --global` also directly verifies the entire 480-dimensional original tangent matrix for (4,10,12;r20) at both primes; `replay.py` independently reconstructs the literal matrix and checks the saved factors with a separate below-pivot elimination implementation. No unsuccessful attempts occurred in the final runs. All arithmetic is exact modulo p. Nonzero minors over these primes give complex rank witnesses via integer lifting. No extrapolation from the tests is used in the mathematical theorem.

`arithmetic.py` enumerates the family of section 3 using the shared-column conditions (2), rather than the stronger one-mask condition (4). With 4<=a<=30, a<=b<=300, 1<=k<=60 and the indicated m range, 14,287 distinct perfect ordered formats satisfy the sufficient conditions, of which 2,358 have reduced numerator p>a and 800 have L_masks>C (the particular witness requires sharing columns). These are a method-specific coverage count, not a count of previously unresolved problems, and not an estimate of conjecture progress. The proof applies to arbitrary parameters satisfying its conditions, independent of these bounds. The obstruction family's first 10,001 positive t values pass the arithmetic audit. No exhaustive scan of arbitrary perfect formats or novelty comparison was made. `check_lean.sh` was executed, returning exit 127 because lake is absent; no Lean kernel verification. All files are preserved with SHA256SUMS.
