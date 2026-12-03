# F-035 — Global diagonal-block perturbation and the arbitrary-support budget

2026-12-02. Paper-level exact mathematics (not Lean-accepted). The full Friedland conjecture remains open. This note uses the genuine tensor Jacobian, not a conjectural local-span hypothesis. Novelty relative to the literature is not asserted.

## 1. Global theorem

Let k>=2, A,B>=1, a=kA, b=kB, r=kAB. For every positive integer c with

    c <= A+B+floor((A+B-2)/(k-1)),

there exists a configuration of exactly r rank-one factors in C^a x C^b x C^c whose full derivative is surjective. Consequently grank_C(a,b,c)<=r. If k-1 divides A+B-2 and c=(k(A+B)-2)/(k-1), dimension count gives equality: grank_C(a,b,c)=r, because a+b+c-2=kc. More generally equality follows wherever the dimension-count ceiling is r. No bound on k,A,B is imposed.

### Proof

Use bases e_{g,i}, f_{g,j} for group indices g in Z/kZ, 1<=i<=A, 1<=j<=B. Index the r points by t=(g,i,j). Fix distinct real numbers lambda_t, and z_t=(1,lambda_t,...,lambda_t^(c-1)); every set of at most c of these vectors is independent. Define

    x_{gij}=e_{g,i}+eps sum_{h != g} P_{gijh} e_{h,i},
    y_{gij}=f_{g,j}+eps sum_{h != g} Q_{gijh} f_{h,j}.

For fixed constants P,Q, suppose the full Jacobian fails surjectivity over C(eps). Then there is a nonzero annihilating trilinear form H(eps) with polynomial coefficients, after clearing denominators, and H(0) != 0 after dividing out the greatest common power of eps. Write H0=H(0). For all t, the three actual dual derivative conditions are

    H(eps)(x_t,y_t,v)=0 for all v,
    H(eps)(u,y_t,z_t)=0 for all u,
    H(eps)(x_t,w,z_t)=0 for all w.

At eps=0 all diagonal cells H0(e_{g,i},f_{g,j},-) vanish. For each off-diagonal cell L_{gh,ij}=H0(e_{g,i},f_{h,j},-), g != h, the equations make L vanish on all B vectors z_{g,i,j'} and A vectors z_{h,i',j}. These sets of point labels are disjoint. If c<=A+B, independence implies H0=0 and even the initial configuration suffices. Otherwise w=c-A-B>0, and each L_{gh,ij} has a w-dimensional space of possibilities. We have (k-1)w<=A+B-2 by hypothesis.

For t=(h,i,j'), s=(h,i,j), j' != j, subtract H(eps)(x_s,y_s,z_t)=0 from H(eps)(x_t,y_s,z_t)=0, divide by eps and specialize to 0. This gives the genuine first-order condition

    sum_{g != h}(P_{hi j' g}-P_{hijg}) L_{gh,ij}(z_{hi j'})=0.

For t=(g,i',j), s=(g,i,j), i' != i, subtract H(eps)(x_s,y_s,z_t)=0 from H(eps)(x_s,y_t,z_t)=0. The analogous condition is

    sum_{h != g}(Q_{gi'jh}-Q_{gijh}) L_{gh,ij}(z_{gi'j})=0.

These equations couple off-diagonal blocks but do not couple different local index positions (i,j). For any fixed position, select integers u_d (1<=d<=k-1) with 0<=u_d<=w and

    max(0,(k-1)w-(A-1)) <= U=sum_d u_d <= min(B-1,(k-1)w).

The interval is nonempty, and any integer U in it can be written as this sum by filling capacities w. For every column group h, assign u_d distinct indices j' != j to row group g=h+d, disjointly for all d. For every row group g, assign w-u_d distinct indices i' != i to column group h=g-d, disjointly for all d. Assign unused indices no target. Set P_{hij*}=0, then P_{hi j' *} to the unit vector of its assigned target (or zero); likewise Q_{gij*}=0 and Q_{gi'j*} to unit vectors of their targets. This specializes the two systems to w evaluations for each L_{gh,ij}. The extra labels are from row i in group h except j and column j in group g except i. They are mutually distinct and disjoint from the original B+A labels. Thus A+B+w=c independent vectors annihilate each L; every L vanishes at this position.

Fix bases of all the w-dimensional annihilator spaces using the fixed z. At each (i,j) the coefficient matrix is polynomial in the *same global* parameters P,Q and the preceding specialization witnesses a nonzero maximal minor. Different positions may require different specializations, but their minors' finite product is a nonzero polynomial over C. Hence one common choice of P,Q gives injectivity at every position. With that choice the supposed H0 vanishes on every cell, contradiction. The original Jacobian is therefore full rank over C(eps), and some nonzero complex eps makes it surjective. This proves the claimed bound, with exactly r points, and the dimension-count lower bound proves equality at the stated perfect formats. The same proof works over Q using rational Vandermonde nodes and nonzero polynomial evaluation over an infinite field; alternatively use the existing bounded-grid bridge to the original Lean statement. No Lean execution is claimed.

## 2. A family outside the earlier disjoint-block criterion

Choose k=3, A=B=m, c=3m-1. Then grank_C(3m-1,3m,3m)=3m^2 for every m>=2 (axis permutation). For odd m>=3 the F-034 disjoint-block criterion cannot establish these formats, even permitting any of the three axes as the split axis. At the perfect dimension count each individual block must satisfy its count with equality, since total slack is zero. Splitting the axis 3m-1 requires the block width to be divisible by 3m-1 because gcd(3m^2,3m-1)=1; the only possible block then requires 3m^2 marks, exceeding the smaller remaining dimension 3m. Splitting either 3m axis requires m_i=m times width, with m_i<=3m-1, hence width<=2. The F-034 width>=2 condition allows only pairs, and 3m is odd. Thus this is a genuine escape from that criterion, not a claim of new previously unknown mathematical cases.

## 3. Arbitrary support: exact budget and sufficient global perturbation map

For any support S of r distinct grid cells in [a] x [b], place one point per cell with fixed Vandermonde third factors. Let d_i, e_j be row and column degrees. The dual kernel at eps=0 consists of a form L_{ij} on C^c at each missing cell; it vanishes on all z_t incident to its row or column. Distinct labels imply this space has dimension max(0,c-d_i-e_j). The whole residual dimension is D=sum_missing max(0,c-d_i-e_j). Let x_t=e_i+eps p_t, y_t=f_j+eps q_t for arbitrary perturbation vectors. For ordered distinct s=(i,j),t=(i,j') in the same row, subtract the same two actual dual equations as in section 1 to obtain

    sum_{l:(l,j) notin S} (p_t[l]-p_s[l]) L_{lj}(z_t)=0.

For ordered distinct s=(i,j),t=(i',j) in the same column obtain

    sum_{h:(i,h) notin S} (q_t[h]-q_s[h]) L_{ih}(z_t)=0.

These are E=sum_i d_i(d_i-1)+sum_j e_j(e_j-1) scalar equations in D residual unknowns. If their matrix has rank D for any choice of S,p,q,z, the leading-coefficient argument in section 1 proves surjectivity of the original global Jacobian with r points. This is a sufficient first-order criterion, not a necessary one; higher-order perturbations may succeed where it fails.

Exactly,

    E-D = r(a+b+c-2)-abc - sum_missing max(0,d_i+e_j-c).

Indeed sum_missing(d_i+e_j)=(a+b)r-sum_i d_i^2-sum_j e_j^2. When no missing cell is overcovered, the final sum is zero. For r=ceil(abc/(a+b+c-2)), the remaining slack is nonnegative.

For all ordered dimensions 3<=a<=b<=c with c>=10, a support with balanced degrees and no overcoverage exists. Since r<=ab, give each row floor(r/a) or ceil(r/a) cells and assign consecutive columns cyclically, continuing the column counter between rows. There are no duplicates in each row, and columns have floor(r/b) or ceil(r/b) degree. Put s=a+b+c-2. Then

    d_i+e_j <= ceil(r/a)+ceil(r/b)
              < c(a+b)/s + 1/a+1/b+2
              <= c(a+b)/s + 8/3 < c.

The last inequality follows from c(c-2)/s >= c(c-2)/(3c-2)>8/3 for c>=10 (equivalently 3c(c-10)+16>0). Thus the first-order equation count is sufficient at the expected number of points for all such dimensions. However the coefficient differences are coupled across equations, so a dimension count is NOT a full-rank proof. The global injectivity for arbitrary admissible a,b,c is open.

## 4. Actual computational regressions and limitations

The accompanying `friedland_global_diagonal_perturbation.py` independently builds each residual first-order map, and (for eight distinct small formats) the original full tensor Jacobian over GF(1009); all eight have full row rank at the expected r. Two full Jacobian cross-checks over GF(1013) pass. Seven larger parameter choices check every residual-position matrix. All tested factors in these regressions were found using a deterministic pseudorandom seed, not a symbolic universal formula. The proof in section 1 does not depend on the regressions.

`friedland_global_support_probe.py` tests the arbitrary-support method on 15 shapes over GF(1009), checking the exact budget identity in each. Eleven first-order systems have full column rank; the other four fail in the tested choices, including the known defective (3,3,3), (3,5,5), and two admissible nondefective candidates (5,15,35) and (6,18,49). In particular the latter two have nonnegative slack but the tested first-order systems are deficient. These are failures of tested specializations, not a proof of their intrinsic first-order defect and not counterexamples to Friedland. The actual full Jacobians for (6,6,6), (7,8,9), (8,9,10) have ranks 216,504,720 respectively, at r=14,23,29. Thus the earlier (7,8,9) split obstruction is escaped in an exact finite example; the diagonal-block theorem independently escapes the split obstruction on an infinite family.

Run in the same directory (NumPy and Numba installed):

    python friedland_global_diagonal_perturbation.py
    python friedland_global_support_probe.py

Both executions completed; `.log` files preserve outputs. The arbitrary-support probe intentionally records failed specializations and returns normally; it is not an assertion that all 15 pass. No Lean/lake available in the execution environment. No proof of all cases or formal PR acceptance claimed. For a full proof it remains necessary to choose supports and perturbations with global injectivity (or a different global construction) for all remaining admissible formats, and to formalize the result. In particular this method needs to handle the non-divisibility of a,b,r, and near-unbalanced formats; adding local certificates alone is not a solution.

Reference: Friedland, On the generic and typical ranks of 3-tensors, Linear Algebra Appl. 436 (2012), 478–497, arXiv:0805.3777, Conjecture 5.1; F-034 and shared ledger section 16 for the previous constrained disjoint-block criterion.
