# Grouped normal elimination, exact transfer, and an all-rank construction bound

2026-12-02 JST (continuation of CONTACT-CUBIC-20261202). Descriptive identifier GROUP-TRANSFER-20261202. M (paper proofs), C (exact finite regressions), Lean P (not run), original conjecture O (open). No literature priority or new previously unresolved format claimed. The results are independent of the unproved parts of F034, Fourier repair, interpolation balance, and contact-curve exclusion. They use the standard annihilator of the affine Segre tangent span. The aim is a global construction for arbitrary expected r, not an additional list of necessary contact conditions.

## 1. Setup and exact defect/surplus at a coordinate-group configuration

Let a,b,c>=3, max(a,b,c)<=r<= (a-1)(b-1)+1 for the ordered critical application (more generally 1<=r<=ab-a-b+2 and the conditions on the groups below). Put s=a+b-2, D=ab-r, sigma=rs-cD=r(a+b+c-2)-abc. Work over C. Choose generic pairs (x_i,y_i), i=1,...,r, and V=(span_i x_i tensor y_i)^perp, dim V=D. Let N_i={M in V: M(x_i,-)=M(-,y_i)=0}; write U_i:V→V/N_i. Each dim(V/N_i)=s, since at one mark the independent other r-1 pair evaluations on the (a-1)(b-1)-dimensional two-sided annihilator leave dimension (a-1)(b-1)-(r-1)=D-s>=0. Generic independence of pair evaluations on a coordinate tensor product follows by specializing to coordinate pairs; conditional quotients and finite intersections of rank-open sets justify simultaneous statements. For any third-factor columns z_i=(z_ig)_g, the original annihilator is identified exactly with the kernel of

    Q(Z): V^c → direct_sum_i V/N_i,
    (H_g)_g ↦ (sum_g z_ig U_i H_g)_i.

Indeed the third-axis derivative requires all H_g in V, and the two other derivatives are exactly the quotient equations. Thus rank(original Jacobian)=rc+rank Q(Z), for all Z (allowing the third-axis raw columns; nonzero generic triples suffice for dominance).

Partition the r labels into c groups G_g of sizes m_g with 0<=m_g<=min(a,b), and specialize z_i=e_g for i in G_g. At ordered critical expected r, balanced m_g=floor/ceil(r/c) always satisfies this assumption: r<=ac and thus ceil(r/c)<=a (also follows from abc/(a+b+c-2)<=ac); r>=c. Let P_g stack the U_i for i in G_g, and W_g=ker P_g=intersection_{i in G_g}N_i. Annihilating all first/second factors in G_g leaves matrices on the quotient dimensions a-m_g,b-m_g. The other r-m_g pair evaluations are generic in that quotient. Consequently

    q_g=(a-m_g)(b-m_g)-(r-m_g)=D-m_g*s+m_g(m_g-1),
    delta_g=dim W_g=max(0,q_g),
    kappa_g=dim coker P_g=m_g*s-D+delta_g
                          =m_g(m_g-1)+max(0,-q_g).       (1)

These formulas include empty groups. At the grouped configuration Q_0=direct_sum P_g. Put delta0=sum delta_g and G=sum m_g(m_g-1). Then rank Q_0=cD-delta0 and

    sum kappa_g=delta0+sigma,
    delta0-G=sum max(0,-q_g)-sigma.                       (2)

All formulas follow over characteristic zero without extrapolation.

## 2. Exact arbitrary-Z elimination

Fix generic first two factors. For each P_g choose an invertible pivot minor of order D-delta_g (empty minor allowed). Their union gives a pivot of size R0=cD-delta0 in Q_0. Use these SAME rows and columns in Q(Z), arranged as [A B; C F]. det A(Z) is not identically zero, since it is nonzero at Q_0. Thus on a nonempty open set of arbitrary Z,

    S(Z)=F(Z)-C(Z) A(Z)^(-1) B(Z),
    rank Q(Z)=R0+rank S(Z),
    size S(Z)=(delta0+sigma) × delta0,
    corank original J=delta0-rank S(Z).                  (3)

This is an exact equivalence of generic full row rank to full column rank of S, including all higher orders of perturbation, with no divisibility or parity assumption. In particular at expected r, S has at least as many rows as columns. Multiplying by det A clears denominators but does not prove maximal rank. Formula (3) does NOT claim that S has generic independent entries. Its dependence on all real factor variables is essential. It specializes the elementary Schur formula to the actual Segre normal arrangement and gives exact smaller dimensions for every partition. Earlier F043 studied general Schur expansion; the new element is the grouped normal formula (1) and explicit transfer bounds below, not Schur elimination alone.

## 3. All-rank constructive first-variation bound (single-source transfers)

For a source group g and a distinct target group h, put

    t_gh=min(m_g,a-m_h)*min(m_g,b-m_h),
    w_gh=min(delta_h,max(0,t_gh-m_g)).                     (4)

For every permutation pi of group indices with no fixed points,

    generic corank J <= delta0 - sum_g w_{g,pi(g)}.        (5)

This is a direct construction bound for arbitrary r in the stated range, not a necessary condition. One can maximize the sum using a finite maximum-weight assignment on the c groups. If (5) is zero at expected r, the original rank equality follows. If positive, it does not decide the conjecture. No claim of optimality over all prior constructions.

Proof. Perturb ONLY third factors: for i in G_g take z_i=e_g+epsilon theta_i e_{pi(g)} with pairwise distinct theta_i within each group. For distinct i,j in G_g, the functional H↦H(x_j,y_i) factors both through U_i and through U_j. Their difference is a left relation of P_g. The first variation evaluated on this relation and a tuple in ker Q_0 has value (theta_i-theta_j) H_{pi(g)}(x_j,y_i). These are actual equations of the projected derivative from ker Q_0 to coker Q_0. Consequently the rank gain on the target W_h is at least the rank of all off-diagonal evaluations x_j tensor y_i, i≠j in G_g, on W_h.

We compute that rank exactly for generic pairs. If delta_h=0 it is zero. Otherwise quotient A,B by the factors in G_h, dimensions p=a-m_h,q=b-m_h, so W_h is the annihilator of the other r-m_h evaluations. Within the source group the projected x's and y's span generic subspaces of dimensions min(m_g,p),min(m_g,q), whose tensor product has dimension t_gh. Its full grid of products contains the m_g diagonal evaluations, independent since r-m_h<pq and generic pairs are independent. The remaining r-m_h-m_g independent generic rank-one evaluations have maximal rank modulo the full grid: every rank-one coordinate pair together spans the whole quotient tensor space, so one can choose them successively outside the current proper span until full dimension. This is a nonempty open condition. Thus adding all off-diagonal products to the original evaluations increases their span by

    min(pq,t_gh+r-m_h-m_g)-(r-m_h)=min(delta_h,t_gh-m_g).

This proves (4) in every case. Since pi is a permutation, each source is used only once and each target gets independent equations on its own component W_h. The projected first derivative therefore has rank at least sum w. To see that projected-derivative rank k raises the generic rank by at least k, choose bases making Q_0 a pivot identity and zero residual. The Schur residual along the perturbation has leading term epsilon times that derivative; a nonzero k-minor gives rank at least R0+k for generic epsilon. This proves (5). All finite rank-open conditions on the pairs hold simultaneously. END.

At all ordered critical formats an explicit upper bound on generic tensor rank is the least integer R from expected r through (a-1)(b-1)+1 for which the right side of (5) is zero with balanced groups and some derangement. This set is nonempty: at R=(a-1)(b-1)+1 all N_i=0, R>=c, and every nonempty group has W_g=0. This is not asserted to improve every previous bound (and the boundary upper bound itself is known). It is not the desired exact bound unless that least R equals expected r.

## 4. Simultaneous use of the surplus equations; exact donor/sink construction

Select disjoint donor groups I with W_g=0 and remaining groups J (sinks). Keep z_i=e_h for i in sink G_h. At donor G_g, set z_i=e_g+sum_{h in J} theta_ih e_h with arbitrary coefficients. The sink equations give H_h in W_h. The donor equations are

    P_g H_g=-stack_{i in G_g}(sum_{h in J} theta_ih U_i H_h).

Since P_g is injective, H_g exists uniquely if and only if the RHS is zero modulo im P_g. If L_g is the quotient map to coker P_g, the exact transfer map is

    T: direct_sum_{h in J} W_h → direct_sum_{g in I} coker P_g,
    (H_h)_h ↦ ( L_g stack_i sum_h theta_ih U_i H_h )_g.     (6)

The annihilator of the original full Jacobian is isomorphic to ker T. This is an exact equality (not merely a first-order lower bound), and the same coefficients may simultaneously connect a donor to many sinks. For general donors with W_g nonzero the same argument gives an extra direct kernel dimension sum_{g in I}dim W_g; to attain full rank in this acyclic construction those dimensions must vanish. In particular the construction is impossible if the total donor cokernel dimension is less than delta0. This is only an obstruction to this construction, not to Friedland.

For a donor consisting of two labels i,j, take z_i=e_g, z_j=e_g+sum theta_gh e_h. The equations read H_g in N_i, H_g+sum theta_gh H_h in N_j. Hence the constraint is exactly

    sum_h theta_gh H_h = 0 modulo (N_i+N_j).               (7)

This includes the surplus when N_i intersect N_j=0. Under that assumption H_g is unique. If r=c+p with 0<=p<=c, use p double groups and c-p single groups. When 2s-D>=2 (equivalently r>=(a-2)(b-2)+2), common-normal formula (1) gives N_i intersect N_j=0. The transfer (7) then has (c-p)(D-s) columns and p(2s-D) rows; the difference is exactly sigma. This is a coupled pair-sum problem in actual Segre normals, not an assertion that those quotients are independent. If r is at expected value there is no count obstruction for (7), but a general proof of its injectivity remains missing. Known defective (3,odd,odd) can pass the count as expected.

## 5. Infinite obstruction to gauge-only repair

The gauge functionals from two labels in each group comprise at most G=sum m_g(m_g-1) rows; any scheme using only them has rank gain <=G, regardless of all coefficients and assignment. Equation (2) gives the explicit necessary budget condition. For example take h>=2, b>=2h, b>2(h-1)^2 and b>h(h-1), a=2h, c=b+2h-2, r=hb. The parameter count is exact. Balanced groups by c have sizes h-1,h, with b-2(h-1)^2 large groups and 2h(h-1) small groups. Direct substitution gives q_large=-h(h-1)<0 and q_small=b-h(h-1)>0. Consequently delta0-G=(b-2(h-1)^2)*h(h-1)>0. For EVERY such b, merely repairing all within-group gauge equations cannot prove full rank. This family is already known to be solvable (also overlaps previous Fourier family I). It is not a conjecture counterexample, nor a limitation on all first-order methods or all group orientations. It shows why the extra max(0,-q_g) term in (1) cannot be omitted in a general proof.

## 6. Executed regressions and limits

`verify.py` ran exact integer modular RREF over GF(101), GF(103). 42 parameter/prime cases (17 expected-r formats plus four additional rank cases, one repeats an expected-r format). Selected generic pair samples require the predicted normal dimensions and pair gains; finite-field success is not the proof of the generic formulas. All 320 pair gain comparisons, all 42 projected-derivative lower bounds, all 42 exact donor/sink elimination ranks, all 42 exact arbitrary-Z Schur ranks, and 108 direct original Jacobian rank comparisons agreed. The two known exceptional formats had final dense Schur corank 1 at both primes. Fifteen other expected-r formats had dense Schur full column rank at both primes. These overlap existing finite witnesses and do not count as newly solved open formats. Three larger formats use the exact reduced operator without computing the literal full Jacobian. Samples with sigma<0 are intentionally included; a negative sigma makes full column rank impossible. No finite-field failure is taken as proof of complex defect. The actual donor/sink construction fails for several tested cases, and one small-prime sample (6,6,6) had deficit 1 while the other prime had full rank. Assignment construction often improves with higher orders, but (7,8,9) remained corank 3 with tested assignment perturbations. Dense Schur gave full rank in that example. The universal nonvanishing of (3) is unproved.

`arithmetic.py`: 117,705 ordered critical formats (3<=a<=20, a<=b<=40, b<=c<=B). All exact identities (1),(2) checked; 98,938 gauge-only budget failures for this balanced grouping orientation, 40,219 insufficient donor-only budgets, 3,570 initial full cases, 102,518 with r a nonmultiple of all axes. 297 integer checks of the symbolic infinite obstruction family. These are arithmetic checks of specific constructions, not a census of generic defects or solved formats. Python 3 and NumPy/SciPy; no Lean/lake available. See verification.log, arithmetic.log. No official PR change. GitHub ledger/README entry attempts returned HTTP429; final retry result reported separately. Literature novelty not verified.

Remaining: prove maximal rank of the actual global residual (3) for arbitrary dimensions, using all surplus equations and possible higher-order/cyclic interactions. Pair-sum criterion (7) is a possible first step where its hypotheses apply, but cannot replace the all-format problem. Neither budget equality, genericity of separate blocks, nor finite computations establish arbitrary-r injectivity. Original Friedland conjecture still open.

References: S. Friedland, On the generic and typical ranks of 3-tensors, LAA 436 (2012) 478–497, Conjecture 5.1, https://arxiv.org/abs/0805.3777 ; Abo–Ottaviani–Peterson, Induction for secant varieties of Segre varieties, https://arxiv.org/abs/math/0607191 ; Chiantini–Ottaviani, On Generic Identifiability of 3-Tensors of Small Rank, https://doi.org/10.1137/110829180 ; formal statement https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; shared-ledger preceding F043 and CONTACT-CUBIC-20261202. No claim that generic uniqueness results with a known factor prove the full Friedland assertion.
