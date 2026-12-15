# RECT-H3: nonuniform coordinate-probe transfer and exact grid obstruction

2026-12-15 JST. Continuation of the local three-arm cut/tilt manuscript, especially Sections 1--4 and 10. The definitions and proofs of actual tangent gluing, the bounded integer factor lemma, and previous overlap recovery are retained. This paper changes the uniform coordinate-probe hypothesis and resolves the arithmetic feasibility of a proper supported split (NOT its local geometric rank). It does not prove arbitrary H3.

## 1. General nonuniform coordinate probes

Let (d,y,z) be positive dimensions, y,z>=2. The mixed tangent conditions consist of p full owners, alpha-p additional A arms, beta-p additional B arms, gamma-p additional C arms. All factors are freely generic except the three necessary ties at every full owner. As usual the expected lower bound on the conormal dimension is [dyz-d alpha-y beta-z gamma+2p]_+.

Choose integers k_i in [0,z-1] for the y rows, not necessarily equal, put q0=sum_i k_i, K=max_i k_i, and r=alpha-p-q0>=0, ell=p+r. There are M receiving scalar axes a and D donor scalar axes j, d=M+D. Each receiver has o_a in {0,1} owner (sum o_a=p), with b_a,h_a total B,C arms including that owner; require o_a<=b_a<=z-K, o_a<=h_a<=y. The first q0 exterior A probes are coordinate-row probes with a generic k_i-plane U_i in C for row i, the remaining r freely generic probes. The B-arm C factors on receiver a span a generic b_a-plane W_a. The h_a C-arm Y factors at a are free. An owner ties one C and one Y factor to its own A probe.

Donor j has B_j ordinary B arms, no owners or C arms, 0<=B_j<=z-K. Thus the actual count beta=sum_a b_a+sum_j B_j and gamma=sum_a h_a. Define

    m_ai=z-k_i-b_a,
    s_a=sum_i m_ai - h_a*(z-b_a) - (ell-o_a),
    sigma_a=max(0,s_a),
    E_j=sum_i e_ji, e_ji=z-k_i-B_j>=0.

Overlap recovery: allow all extra C arms on a mixed nonowner axis to tilt to donors, and all extra B/C arms on an owner axis to tilt to donors, with powers delta^2 for B and delta for C, exactly as in prior Section 10. Use L_j the actual list of extra donor evaluation pairs: b_a pairs per tilted C arm (possibly all); one pair using the own Y factor per tilted B arm. For the stated exact-count case recover ALL b_a*h_a-o_a crossings. If no tilts are wanted, allow only owner b=h=1 or nonowner b*h=0. More generally recovery of a subset supplies the same upper bound with its smaller list. Let w_j=|L_j|, C_j=ell+w_j-E_j.

Choose a list of actual slots (j,a,i), repeated slots allowed, with counts n_a, t_j, h_ji and f_ja, respectively total for receiver a, total for donor j, row i at donor j, pair j,a. Require C_j>=0 and

    t_j<=min(B_j,C_j), n_a<=sigma_a,
    h_ji<=k_i,
    # slots at receiver a,row i <=m_ai,
    f_ja<=B_j-t_j.                                          (1)

For every donor use the following structured gate. Move into L_j each original owner pair whose Y or C label occurs in L_j, counting L0_j such moved owner pairs. The other ell-L0_j pairs are freely generic conditional on those structured labels. Assign each DISTINCT Y label in the structured list to one row; let W_ji be the number of DISTINCT C labels in that row. Require

    sum_i min(h_ji+e_ji,W_ji)+ell-L0_j >= t_j+E_j.           (2)

If L_j is empty, (2) is just ell>=t_j+E_j. If all extra pairs have mutually different labels and no shared owner labels, ell+w_j>=t_j+E_j suffices instead, by free generic evaluations. All counts and assignments are integer conditions. They involve no unidentified generic-rank assumption.

**Theorem 1.** Under (1),(2), actual generic conormal dimension Kgen satisfies

    [dyz-d alpha-y beta-z gamma+2p]_+ <= Kgen
        <= sum_a sigma_a - sum_j t_j.                      (3)

If every crossing was recovered, sum s_a-sum C_j equals the raw expected count inside the positive part. Thus if all s_a>=0 and sum t_j=min(sum s_a,sum C_j), (3) is exact. In particular when local total budget is superabundant and all receiver slots are filled, the mixed span is full. Unlike the former uniform theorem, q0 can be any nonnegative integer and k_i can be zero for some or all rows. It permits heterogeneous free donor dimensions even at one fixed donor.

### Proof: exact row spaces

For receiver a, after B conditions, row i ranges in M_ai=(U_i+W_a)^perp, a generic m_ai-dimensional subspace of the common (z-b_a)-dimensional W_a^perp, independently by row (conditional on W_a). This includes k_i=0, where M_ai=W_a^perp. For any row subset J the h_a C-arm restrictions have rank min(sum_(i in J)m_ai,h_a*(z-b_a)). To witness it, choose full-spark Y coefficient columns, and for row i choose m_ai DISTINCT coordinate axes in W_a^perp, laying the incidences cyclically in order through all z-b_a coordinates. Each coordinate is used either floor or ceil of the average number of incidences; since each row uses at most z-b_a coordinates it has no repeated incidence. Each output coordinate contributes the lesser of its incidence count and h_a; total gives the assertion. If z=b_a then all m_ai=0 and the assertion is trivial. The U_i lift these plane choices independently. All subset-rank conditions are open and simultaneous. The additional ell-o_a rank-one evaluations on each axis reduce any residual supported on J by their count truncated at its dimension; the own owner pair is already redundant, the other owner/free pairs are actual independent free factor pairs conditional on this receiver. Thus residual supported on J has dimension

    [sum_(i in J)m_ai - h_a*(z-b_a) - (ell-o_a)]_+.

The rank of the row evaluation spaces on J in the full residual dual is min(sigma_a,sum_(i in J)m_ai). Consequently any vector of row quotas bounded individually by m_ai and totaling <=sigma_a has independent actual C tests: apply the independent-representative theorem for linear subspaces (proved by induction with a tight sublist, or quotient a nonzero line if all proper sublists are slack). The rank opens meet on the actual common factors.

### Proof: actual donor transfer

For a particular donor choose h_ji independent slot vectors u_il inside U_i. Their joint t_j-dimensional span Q meets each U_i exactly in its own specified slots. This is possible by first choosing independent slots and extending U_i around them generically, because t_j<=B_j<=z-max k_i. Choose general (B_j-t_j)-plane V complementing Q. Then Q+V meets U_i in exactly its slots, and U_i+Q+V has codimension e_ji+h_ji. Choose h_ji perturbation vectors a_il and e_ji completion vectors L_ib making a quotient basis. Perturb u_il(eps)=u_il+eps a_il. As in the previous quotient-pole construction, for nonzero generic eps the C space is the direct sum of U_i, V_j(eps)=span(all u(eps),V), and the L_ib directions. Projection pi_ji onto V_j(eps) and the L coordinate forms lambda_ib satisfy

    eps*pi_ji(c) -> sum_l g_il(c) u_il,
    lambda_ib -> lambda_ib^0,

where the g_il and lambda_ib^0 are the independent quotient dual basis at eps=0. This follows by dividing the slot columns of the matrix in C/U_i by eps and inverting the resulting invertible limiting matrix. It holds also for k_i=0: then there are no pole columns in that row.

Replace the moving slot basis vector by w_il(eps)=u_il(eps)+w'_il with w'_il in V; attach it to B arm whose A factor is donor basis direction + assigned receiver basis direction. The remaining V basis B arms are purely donor. Let P_ja be the projector onto exactly these assigned slots in that actual common moving basis. The B equations and coordinate A conditions solve donor row G_j as

    G_j(i,c) = -sum_a F_a(i,P_ja*pi_ji(c)) + sum_b x_jib lambda_ib(c).

There are exactly E_j unsolved donor scalars. Multiply ell+w_j evaluation equations by eps and rescale these scalars by eps. At zero the coefficient matrices on the t_j receiver tests F_a(i,w'_il) and E_j rescaled donor scalars have row-supported columns e_i* tensor g_il and e_i* tensor lambda_ib^0. In row i they are independent of dimension h_ji+e_ji. For structured evaluations choose each Y label equal to its assigned row: the distinct C labels impose min(h_ji+e_ji,W_ji) independent equations, simultaneously for every row by intersection of nonempty opens in the actual C labels. Remaining ell-L0_j free pairs achieve independent rank up to the remaining column dimension (rank-one scalar evaluations span the ambient dual), so (2) gives full column rank. If extra labels are all free the same spanning argument applies directly.

For each one receiver, its f_ja slots at donor j have freely generic independent test C vectors on varying V because f_ja<=dim V; equivalently one can specify them as the first f_ja basis vectors in V before imposing the generic-intersection conditions. The required U_i and V incidence opens have dominant projection onto such vectors. Choices across donors are independent. Row independence just proved then gives independent tests for this receiver, using the quotas in (1). Coefficient and test rank opens coexist on the same irreducible parameter space. Nonzero limiting minor persists for some finite nonzero eps and kills all E_j donor variables and at least sum t_j receiver dimensions. This proves (3) before tilts.

If crossings are recovered, form the actual tilted B and C factors e_a+delta^2 e'_j and e_a+delta e'_j, preserving the owner's genuine factors. Subtract the B and C equations at each crossing and divide by delta or delta^2 as appropriate (as in the preceding paper, Section 10). Their limiting equations give exactly the extra donor probes L_j, with the unperturbed receiving equations recovered at delta=0. Fix first the finite eps for which the augmented limit is full to the claimed rank, then a sufficiently generic finite nonzero delta; these are successive limits, not independent Laurent coefficients. The resulting factors are actual mixed arms. Total recovered crossings b_a*h_a-o_a account exactly for discrepancy between sum s_a and raw global count: sum_i m_ai=y(z-b_a)-q0, hence

    sum_a s_a - sum_j(ell-E_j) - sum_a(b_a*h_a-o_a)
        = dyz-d alpha-y beta-z gamma+2p.

This establishes the lower bound and the equality assertion. QED.

## 2. Integral flow sufficient condition for uneven rows

Group rows by equal k value k_g, with group sizes y_g; m_ag=z-k_g-b_a. Fix formal donor bounds T_j<=min(B_j,C_j,sum k_i). For every j,a,g choose nonnegative integer pair-group caps v_jag with sum_g v_jag<=B_j-T_j. Use network source -> donor j cap T_j -> donor-group (j,g) cap y_g*k_g -> receiver-group (a,g) cap v_jag -> receiver a cap y_g*m_ag -> sink cap sigma_a. Integral max-flow yields N slots counted between donor and receiver in each group. Independently in each group, clone left vertices into chunks of y_g incident slots (<=k_g clones) and right vertices similarly (<=m_ag clones). Proper y_g-edge-color by augmenting to a y_g-regular bipartite multigraph and splitting into perfect matchings. Colors give exact row labels in that group. The pair caps over all groups ensure f_ja<=B_j-T_j<=B_j-t_j. All other conditions (1) follow. If (2) holds for the resulting assignment, Kgen<=sum sigma_a-N. This is a constructive sufficient max-flow test (with chosen v,T), not an exact characterization of all possible row assignments. No-tilt case automatically satisfies (2) by the source capacity. For one active row group, recover the sorted-cut formula with receiver sink caps additionally truncated to y_g*m_ag.

## 3. A perfect H3 family outside the uniform positive-k gate in its chosen orientation

For arbitrary integers p>=2, u>=2, choose
    y=p+1, z=2+u(p-1), q0=p, r=0, ell=p.
Use k_i=1 on the first p rows and k_i=0 on the last row. There are p owner receivers b=h=1 and D=p(pu-1) donors, each B_j=z-1. Thus d=p+D=p^2 u, gamma=p, alpha=2p, beta=p+D(z-1).
Each donor has e_ji=0 on active rows and e_ji=1 on the last row, so E_j=1 and C_j=p-1. No tilts. Each receiver demand s=p(z-3)+1=(p-1)(pu-1). Its active-row capacity p(z-2)>=s. Donor T=p-1<=p, and B_j-T=z-p>=p-1. Thus every cut in the one-active-group graph has capacity enough to fill all receivers, since D(p-1)=p*s. Theorem 1 gives exact fullness for all p,u, with 0<q0<y; no uniform positive integer k could even be chosen in this orientation at alpha-p=q0.

Put p genuine owners per cell in a grid splitting original dimensions into alpha/p,beta/p,gamma/p equal blocks, of sizes d,y,z. At each cell these exact local mixed factors can be freely realized from disjoint incident fiber labels (p full points in cell); finite-open gluing gives full original Jacobian. The sorted original dimensions and count are
    a=z,
    b=2p^2 u,
    c=(p+1)[1+(pu-1)(z-1)],
    n=2p[1+(pu-1)(z-1)].
The first is >=4; b>a; c-b=u[(p+1)(1+pu(p-1))-2p^2]>0 for p,u>=2. The exact local budget yields n(a+b+c-2)=abc and n>c (as 2p>p+1); hence c<(a-1)(b-1). This proves an unbounded perfect sector with genuinely uneven coordinate rows, not a claim of priority or of exclusion from other historical methods.

The rounded projection extension needs no further mixed proof. L=a+b-2=u(p+1)(2p-1), S=a+b+c-2=p u(p+1)z. For every integer m>=1 satisfying c-m>b and
    m < S^2/(ab L+S) = S/[2p u(2p-1)+1],
the ceiling of ab(c-m)/(S-m) remains n, since the drop from n is m ab L/(S(S-m)) strictly between zero and one. Project the actual Jacobian, preserving surjectivity. The ratio exceeds 1 for all p,u>=2 and grows without bound as u grows with p fixed; c-b grows, so the rounded intervals have unbounded lengths. The official bounded integer factors follow from a nonzero full minor polynomial of degree <=2a b(c-m) and the product grid root-bound argument in the previous proof. For perfect cases use degree <=2abc.

## 4. Exact arithmetic of arbitrary supported grids

This theorem is independent of all rank claims. Let dimensions A=a,B=b,C=c, S=a+b+c-2, n integer, R=nS-abc>=0. Assume a,b,c>=3. Partition axes into positive-dimensional coordinate blocks d_i,e_j,f_k. Occupancy p_ijk counts full owner points exactly supported in that cell, sum p_ijk=n. Its mixed tangent budget includes d_i times the A-line total, e_j times the B-line total and f_k times the C-line total, subtracting 2*p_ijk for local full-point double counting. Write local slack

    Delta_ijk=d_i*sum_(i')p_i'jk+e_j*sum_(j')p_ij'k
               +f_k*sum_(k')p_ijk'-2*p_ijk-d_i e_j f_k.

A necessary condition for all local blocks full is Delta_ijk>=0; sum Delta=R. This condition concerns the supported architecture and does not exclude nonsupported factors.

**Theorem 2 (unique exact occupancy).** If R=0, every dimension-count-feasible grid necessarily has

    p_ijk = d_i e_j f_k / S.                              (4)

It is dimension-count-feasible if and only if S divides every block product d_i e_j f_k, equivalently S divides gcd_i(d_i)*gcd_j(e_j)*gcd_k(f_k). No assumption of uniform blocks or constant occupancy.

Proof. Put rho=p_ijk/(d_i e_j f_k). Weighted projections P_A,P_B,P_C average in their respective axis with weights d_i/a,e_j/b,f_k/c, giving commuting idempotents. Dividing the slack formula by cell volume gives

    (a P_A+b P_B+c P_C-2I)rho = 1 + Delta/(d_i e_j f_k).

The space decomposes into the eight images of products of P or (I-P) for each axis. The eigenvalue on the component with P in subset T is sum_(r in T) dimension_r-2; these are all nonzero since each global dimension>=3. The constant solution to the exact case Delta=0 is 1/S and is unique, proving (4). The gcd equivalence follows prime-by-prime (or repeated gcd of products). Conversely (4) is integral under that condition, totals n, and all local slacks zero. This is arithmetic sufficiency only. Moreover choose divisors of the three gcds with product S (allocate prime exponents). Then every feasible nonuniform perfect grid is a coarsening of some uniform one-owner grid. Larger grouped cells may have better actual rank, so this does NOT imply local rank of the smaller grid or equivalence of geometric success.

For R>0, there is also an exact inverse for the occupancy for every prescribed array of local nonnegative integer slacks totaling R:
    rho = 1/S + sum_(T subset {A,B,C}) 
              (prod_(r in T) P_r)(prod_(r notin T)(I-P_r))
                [Delta/(d_i e_j f_k)] / (sum_(r in T) dimension_r-2).
The array is feasible iff cell volumes times this rho are nonnegative integers. Its sum automatically equals n (sum the slack equations). This is an exact arithmetic parametrization of all grid occupancies, not a claim that it yields full geometric rank.

## 5. Exact test for any proper supported split

**Theorem 3.** Fix an axis of dimension A and let L be the sum of the other two dimensions minus 2, so S=A+L. A proper two-block split of this axis into dimensions d,A-d with owner counts p,n-p can satisfy both local dimension budgets iff:
- gcd(n,A)>1; or
- gcd(n,A)=1 and R*m>=L, where m in {1,...,A-1} is the modular inverse of n modulo A.

Moreover any proper supported grid split along this axis must satisfy the same test. Thus at least one of the three tests is necessary and sufficient for existence of ANY nontrivial dimension-count-feasible supported grid (not necessarily full local rank).

Proof. For d and corresponding owner count p the condition from the two-block budget is
    d*R + L*(A*p-n*d)>=0,
and the second budget is (A-d)*R+L*(n*d-A*p)>=0.
If gcd g>1, choose d=A/g,p=n/g, and both hold. If coprime, for every proper d, n*d/A is nonintegral. Either p<=floor(n*d/A) or the complement's owner count <=floor(n*(A-d)/A). Relabel the latter as d if necessary. Thus writing r_d=n*d mod A in {1,...,A-1}, a necessary condition is R*d>=L*r_d. It is also sufficient at that d: set p=floor(n*d/A); the other inequality is automatic. Because gcd=1, d is congruent to m*r_d modulo A, and 1<=d<A implies d<=m*r_d (m*r_d is positive, so the integer multiple subtracted to reduce modulo A is nonnegative). Consequently r_d/d>=1/m, and equality at d=m. Thus a proper split exists exactly when R*m>=L, and d=m is a canonical choice. If a grid has a proper partition of the axis, collapse all other blocks and all but one block of this axis. Summing respective local slacks gives exactly the two inequalities above: summing over other axis indices yields d*n+L*p-d*product(other dimensions). Hence the test is necessary for any grid with that axis split. Conversely the canonical two-block grid meets dimension budgets if the test holds. QED.

Corollary. R=1 and max dimension c<=a+b-2 implies no proper supported grid at all. Indeed gcd(n,A)=1 for every axis from nS=abc+1; m<A<=L for all axes, so R*m<L. More generally the inverse test rules out many near-perfect formats regardless of whether n is prime. Example (5,12,14), n=29,R=1 is strict H3 but all three splits fail. This is not a rank defect, and may be solved by other work. It demonstrates that even arbitrary NONuniform partitions cannot by themselves yield a uniform proof of all H3. The one-cell case remains the original geometric problem. In perfect formats the earlier one-owner arithmetic reduction guarantees some grid, but geometric rank of cells is still needed.

## 6. Sources, scope and replay

Current official problem: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; original: S. Friedland https://arxiv.org/abs/0805.3777 ; induction background H. Abo, G. Ottaviani, C. Peterson https://arxiv.org/abs/math/0607191 . Previous local sources reread: h3_three_arm_transfer/PROOF.md, h3_grid/PROOF.md, h3_row_gale/PROOF.md, h3_column_completion/PROOF.md and sections of h3_reflect/PROOF.md. The finite-open, rank-one evaluation, overlap and quotient-pole proofs above explicitly extend the previous actual constructions. No claim of exhaustive historical audit, Lean proof, or all-format completion.

## 7. Classification of all marginal partitions at small rounding slack

For one retained axis A define q=product(other dimensions)-n and L=sum(other dimensions)-2, so R=nL-Aq. For strict H3, q>0 since n<=product of any two dimensions (indeed n<=ab and a,b are smallest). Let g=gcd(q,L), D=L/g. Necessarily g divides R. Each marginal block of width d and owners p has slack delta=Lp-qd>=0, an integer divisible by g. Therefore at most R/g blocks on this axis can have positive slack. Every zero-slack block has d divisible by D and p=(q/g)(d/D). More generally, if delta=g h, its width must obey
    (q/g)*d = -h mod D,
and p=(qd+delta)/L. Since gcd(q/g,D)=1, the residue class of d is unique (D=1 imposes no restriction). Conversely any positive widths d summing to A and nonnegative h summing to R/g satisfying these congruences produce nonnegative integer p summing to n and meet ALL marginal dimension budgets. This classifies marginal feasibility exactly without a search over owner counts. It also applies to each axis of a multi-axis grid as a necessary condition, not a replacement for its cell-slack test.

In particular R=1 implies g=1 on every axis. All but precisely one block on any split axis have width divisible by L. A split is thus possible only if A>L (and if A>L, write A=sL+t, 1<=t<L; t=0 would contradict R=1; choose s zero-slack blocks of width L and p=q each, the one remaining block width t and p=(tq+1)/L, integral by the congruence). For ordered H3 only the largest axis CAN admit that split. This explains directly why the near-perfect balanced sector with R=1 cannot be solved by any pure supported grid. A full solution requires other deformations, e.g. actual owners supported across more than one block, not merely finer arithmetic packing.

## 8. Reproducibility

Run Python 3 with NumPy:
    python check.py
    python grid_check.py

The first script evaluates actual finite-factor mixed tangent matrices, including common nonzero delta, donor couplings and unequal k_i. A nonzero minor modulo a prime proves a nonzero integer polynomial, hence characteristic-zero existence, but the universal arguments are the symbolic theorems above. The second script checks the arithmetic tests against exhaustive small split choices and exact rational reconstruction of random feasible/slack arrays. It also gives a finite census of all strict H3 formats in a declared range. A failure of the grid test is an obstruction to the supported architecture, NOT a counterexample to Friedland. No entire historical corpus audit, Lean proof or upstream submission. 

## 9. Consequences: upper region can always be split; obstructed forms are projection-terminal

For sorted strict H3 let L=a+b-2, q=ab-n. If c>L, take a block of width L along C carrying q owners. Its slack is zero, and the other block of width c-L carrying n-q owners has slack R. This is legal since q>0, n>ab/2, and n-q>0. Thus EVERY c>L format has a nontrivial arithmetically feasible split, without any gcd hypothesis. More generally if c=kL+t, 0<t<L, use k blocks of width L with q owners each, and tail width t with n-kq=(tq+R)/L owners. If t=0, distribute the extra n-kq>=0 owners among the k equal-width blocks; all local budgets hold. Their actual mixed geometry, with n shared C probes and the indicated owners, still needs proof. If c=L, then n=ceil(ab/2); for odd ab, R=L and the inverse criterion works (or a gcd does), and for even ab one of a,b is even and n is divisible by the other dimension, allowing a split. Therefore every arithmetic no-grid format has c<L.

Also, every no-grid format is terminal under projection from a larger format at the same label count n. Indeed failure of C-axis test implies gcd(n,c)=1 and R*m<L, so R<L. Since c<L, n<=ceil(ab/2), hence q=ab-n>=floor(ab/2)>L for a,b>=4 (from (a-2)(b-2)>=4). Increasing any one of the dimensions by 1 while retaining n changes slack from R to R-(product of the other dimensions - n), and that product minus n is >=q, making the enlarged slack negative. No larger componentwise dimension format admits the same n by any sequence of increases; the dimension-count required rank is nondecreasing in each dimension when the others are >=3. Thus the no-grid cases defeat BOTH pure supported grid gluing and the earlier same-n enlargement/projection method. This does not refute H3 or obstruct more general deformations.

Specifically, the finite census of Section 8 was obtained from the exact modular criterion, not brute tangent rank: 354095 strict formats, 10956 perfect formats, 100 no-proper-grid formats (45 of slack 1), all in c<L and projection-terminal. This is a count of arithmetic obstacles in the stated finite range, not a claim of unsolved mathematical cases. Official H3 and its current R1 child H2 were retrieved; the child excludes four explicit families (4 or 5 first dimensions with c=b+1, and the two even families indicated on the page). The example (5,12,14) survives those exclusions. No upstream submission or exhaustive repository audit.

Three literal nonsupported controls (python no_grid_controls.py) separately verify that the arithmetic obstruction is not a geometric defect: (6,7,9), (6,8,11), (5,12,14) all have full actual Jacobian ranks 378,528,840 respectively modulo 1009 at their required label counts. These finite controls are illustrative only and do not establish the unrestricted theorem. Other replay outcomes: 75 uneven mixed factor profiles with 25 certified full, 37 exact bounds, 36 structured witnesses, 51 with a zero-k row, 3 where no uniform positive k is even admissible; zero retries. Three literal family cores full and 10000 arithmetic perfect/rounded family checks. The modular inverse gate was checked against every proper width in 54000 random axes, and weighted projection reconstruction on 213 actual random arrays. A targeted GitHub default-branch code search for "modular inverse supported grid" in miracleyacchi-lab/math-research returned no matches; this is not an exhaustive literature/priority audit.
