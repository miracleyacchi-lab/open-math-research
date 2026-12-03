# F-046-global — One-axis perturbation with directed transfer of cross evaluations

2026-12-02 JST. Paper-level mathematical proof (M), exact finite regressions (C); Lean not verified (P), original Friedland conjecture open (O). No novelty claim relative to literature or all previous research. Independent of the previous unformalized marked-block theorems. The main result uses actual rank-one factors and exact tangent equations, not an abstract arrangement of generic subspaces.

## 1. General directed-transfer construction

Let a,b,c be positive dimensions, c>=2, r>=1. Let f(r) denote the generic rank over C of the actual Jacobian of the sum of r decomposable tensors of format a*b*c. Partition the r labels into c groups I_h of nonnegative integer sizes m_h. Let tau be a partial function from groups to groups such that tau(g)!=g whenever defined. A group may receive many sources. For each h set

    u_h=max(0,a-m_h), v_h=max(0,b-m_h),
    S_h={g:tau(g)=h},
    t_h=r-m_h-sum_{g in S_h} m_g.

In the u_h by v_h coordinate rectangle, for every g in S_h choose a product rectangle P_g x Q_g of dimensions min(u_h,m_g) and min(v_h,m_g), respectively; these choices are separate for each target h. Write R_h for the cardinality of their union, or zero when there is no incoming source. Then

    f(r) >= abc - sum_h max(0,u_h*v_h-R_h-t_h).                 (1)

This holds for any such arrangement of rectangles. Their union need not be disjoint. It is enough that rectangles have at most the specified dimensions (they may be extended within the ambient rectangle). Thus (1) is a constructive rank bound, valid at arbitrary dimensions and r. It does not assert that such an arrangement always proves full rank at the expected r.

### Proof

Let x_i,y_i be variable factors, and for i in group g set z_i=e_g+eps*lambda_i e_tau(g) when tau(g) is defined, otherwise z_i=e_g. Choose distinct rational lambda_i within each group. Write H_h(x,y)=H(x,y,e_h) for a dual tensor H. The annihilator equations of the actual Jacobian are

    H(x_i,y_i,-)=0, H(x_i,-,z_i)=0, H(-,y_i,z_i)=0.

For distinct i,j in the same source group g, subtract the evaluation of the second equation at y_j from the evaluation of the third equation for j at x_i (with the appropriate sign). Their difference is

    H(x_i,y_j,z_i-z_j)=eps*(lambda_i-lambda_j)*H_tau(g)(x_i,y_j)=0.

Over C(eps) the last equation can be appended to the original system without changing its rank. Append every such equation for every source g. This augmented coefficient matrix is polynomial in eps; evaluate at eps=0. Its system separates into c independent slice systems. In slice h the equations are:

* the r scalar evaluations H_h(x_i,y_i)=0;
* H_h(x_i,-)=H_h(-,y_i)=0 for i in I_h;
* H_h(x_i,y_j)=0 for every i,j in I_g for all g in S_h (diagonals already imposed).

The own-group equations restrict H_h to bilinear forms on quotients of dimensions u_h and v_h for general factors. If either dimension is zero the slice vanishes. Otherwise for this fixed target h specialize its own group to coordinate vectors with independent spans. In the resulting quotient specialize each incoming source group's projected first and second factors to coordinate vectors spanning P_g and Q_g: repeat basis vectors as necessary. Since all ordered pairs from that source are used, exactly the corresponding rectangle of coordinate evaluations is imposed. For the t_h remaining labels, choose coordinate pairs to cover uncovered cells until the smaller of t_h and the number of uncovered cells is reached. This proves the attainable slice rank is at least ab-max(0,u_h*v_h-R_h-t_h). All choices can be lifted to actual nonzero first/second factors. They need not be compatible between targets: for each target there is a nonzero minor polynomial in the SAME x,y variables. The finite product of these minors is nonzero, so there is a common choice satisfying every lower bound simultaneously. The augmented matrix at zero has rank at least the sum of these slice ranks. Its generic rank over C(eps) is at least that specialized rank; the extra equations are already consequences of the actual Jacobian for eps!=0. Choosing a nonzero rational specialization avoiding the nonzero minor's finitely many zeros proves (1). No rank claim is based on an invalid direct substitution at eps=0 or on choosing independent incompatible factors per slice.

## 2. Equal-size cycle: an exact global rank formula

Suppose r=cm, m>=1 and 2m<=min(a,b). Let tau cycle through all c groups. Every group receives exactly one group of size m. In (1) we can take R_h=m^2, t_h=r-2m, u_h=a-m, v_h=b-m. The residual per slice is

    max(0,(a-m)(b-m)-m^2-(r-2m))
       = max(0,ab-m(a+b+c-2)).

Thus f(r)>=min(abc,r(a+b+c-2)). The reverse inequality is the ordinary tangent dimension bound, so equality holds, for every such m and c. No restriction to superabundant or perfect formats, and no unproved local seed.

For ordered critical triples 4<=a<=b<=c<=(a-1)(b-1), define D=a+b+c-2 and r0=ceil(abc/D). If c divides r0, write r0=cm. Then m<ab/D+1/c<a/2+1/c. For odd a, c>=4 implies m<=floor(a/2). For even a, ab/D<=a/2 and the integer c*a/2 bounds r0, so m<=a/2. Hence the exact theorem proves the expected generic rank at every ordered critical triple for which c divides r0. Permuting axes gives the same exact theorem whenever the equal-size hypothesis holds in another orientation.

An unconditional but not optimal upper bound for every ordered triple a,b,c>=2 with a<=b<=c is c*ceil(ab/D). Put m=ceil(ab/D)<=a. If 2m<=a the theorem applies. If 2m>a, a-m<m. If b-m<=m then the incoming rectangle already fills the whole quotient; otherwise the uncovered cells count is (a-m)(b-2m)<=m(b-2)<=m(c-2)=r-2m. Thus (1) gives full rank also in this case. This upper bound may exceed sharper previous bounds; no best-known-bound claim.

## 3. Nonuniform cycle: closed bound at every r

For target group size mu and its source size nu define

    F(mu,nu)=max(0,(a-mu)_+*(b-mu)_+
                    -min(nu,(a-mu)_+)*min(nu,(b-mu)_+)
                    -(r-mu-nu)).

Only pairs of distinct groups with mu+nu<=r are used. If r=cm+t, 0<=t<c, put L=c-t and k=min(t,L). Use L groups of size m and t groups of size m+1. A single directed cycle can have k transitions in each direction between the two sizes: interleave the minority groups with equally many majority groups, insert remaining majority groups consecutively. For t=0 use an ordinary cycle. Then corank <=

    (L-k)F(m,m)+(t-k)F(m+1,m+1)
          +k[F(m,m+1)+F(m+1,m)].                             (2)

Omit zero-multiplicity terms. Take the minimum over all axis orientations. If this upper bound on the corank is zero at r0, Friedland holds for the format. The bound also applies when positive; it is not the actual generic corank formula in general.

A precise limitation of the permutation method: if the format is perfect (rD=abc), alpha=r/c is not integral, a<=b<=c, and every consecutive target/source pair has mu+nu<=a, then the single-source permutation version of (1) cannot certify full rank. Indeed s=a+b-2, d=ab-r, cd=rs, so d=alpha*s. The signed residual before taking positive parts is d-mu*s+mu(mu-1)-nu(nu-1). Its sum over a permutation is zero. If all terms are <=0, they must be zero individually, so (nu-mu)(nu+mu-1)=s(alpha-mu). Nonintegral alpha makes the right side nonzero; nu+mu-1>0 and <=a-1<=s/2. Hence nu-alpha lies on the opposite side of alpha from mu-alpha and |nu-alpha|>=|mu-alpha|. Around every cycle equality would be necessary at each step. Equality forces a=b, mu+nu=a, and alpha=a/2. But alpha=ab/D<a/2 in the ordered critical range a>=4. Contradiction. This is an obstruction to the stated certification scheme, not to the true perturbed Jacobian or to Friedland. It motivates letting several source groups feed one target.

## 4. Multiple incoming sources — a broad nondivisible criterion

Assume a,b>=4, c<r<2c, write t=r-c, L=c-t, s=a+b-2, q=ab-r-s. Use L singleton groups and t double groups. Set

    k1=ceil(max(0,q)/2), k2=ceil(max(0,q-s+2)/2).

The initial slice coranks are max(0,q) and max(0,q-s+2), respectively. A double group can supply two cross evaluations to one target. Full rank is proved whenever

    L*k1+t*k2<=t,
    k1<=t, k2<=t-1,
    k1<=floor((a-1)/2)*floor((b-1)/2),
    k2<=floor((a-2)/2)*floor((b-2)/2).                         (3)

Proof: introduce k1 or k2 demand slots for each target, and match distinct double groups to these slots, forbidding the group's own target. Hall holds: if a subset of slots belongs to only one target, it has at most t or t-1 slots, as required; if it belongs to two or more targets, the union of allowed sources is all t. Total demand <=t. For each target tile its quotient with the needed disjoint 2x2 source rectangles; (3) gives enough such rectangles. Each incoming group contributes four coordinates while replacing its two scalar evaluations, yielding a net two constraints. By (1) all slice coranks vanish. The method allows unused source groups and does not require a cycle or equal sizes. In particular it proves full rank at expected r whenever (3) holds, with no unproved auxiliary existence assumption. This is not a universal claim about (3).

## 5. General perfect fan-in theorem for all integer m

Let m>=1, K>=2, L>=2, and suppose

    s=a+b-2=m(m+1)K, c=KL, r=((m+1)K-1)L,
    d=ab-r=(m+1)(s-m),
    floor((a-m)/(m+1))*floor((b-m)/(m+1)) >= K - 1_{m=1},
    a,b>=2m+1.                                               (4)

These conditions imply r(s+c)=abc (indeed d/s=r/c=m+1-1/K). At the expected r, take L small groups of size m and (K-1)L large groups of size m+1. Large target slice corank without extra transfer is

    (a-m-1)(b-m-1)-(r-m-1)=d-(m+1)(s-m)=0.

Small target slice corank is s-2m. Send one small source group to each small target via a derangement of the L labels (if m=1 these sources have no cross evaluations and can be left unused). Send K-1 distinct large source groups to each small target. The m and m+1 sources contribute altogether

    m(m-1)+(K-1)m(m+1)=s-2m

cross evaluations. The final size bound in (4) permits K disjoint boxes of side m+1 in the small target quotient, or K-1 when m=1. Put each source rectangle in its own box. Every source group contributes independent additional cross evaluations in this coordinate specialization, so (1) gives a full actual tangent. Hence grank_C(a,b,c)=r, by the dimension lower bound. This theorem is valid for arbitrary m, not just m=1, and r is not divisible by c. The proof uses multiple incoming groups, and no finite base certificates.

### Explicit two-parameter unbounded family

For every integer m,T>=1, put

    A=(m+1)^2 T,
    K=(m+1)^2 T^2+mT,
    B=m(m+1)K-2m-A,
    L=mA-(m+1),
    a=A+m+1, b=B+m+1, c=KL,
    r=((m+1)K-1)L.

The identity A(A+m)-(m+1)=(m+1)((m+1)K-1) implies AB+m+1=r. Thus s=m(m+1)K and ab-r=(m+1)(s-m). K>=5,L>=2. Also K>=A+m, hence B>=A; L>=m(m+1), so c>=b. Since r>c and d>=s+1, c<=r<= (a-1)(b-1). Clearly a,b>=2m+1. To verify boxes, let j=A/(m+1)=(m+1)T and e=ceil((2m-1)/(m+1))<=2. The box count is j*(mK-j-e). For m>=2, K>=j^2>=j+2, so mK-j-e>=K; enough. For m=1 the count is 2T*(4T^2-T-1), which is >=K-1=4T^2+T-1 for every T>=1 (equality at T=1, and subtraction positive for T>=2). Thus (4) holds for all m,T, and grank_C(a,b,c)=r at all these perfect ordered critical formats. E.g. (m,T)=(1,1) gives (6,6,10;r18), (1,2) gives (10,28,108;r210), (2,1) gives (12,56,165;r480), (3,1) gives (20,210,836;r3300). In this construction low targets require s-2m>m(m+1) since K>=5, so a single incoming source from a balanced group cannot meet the low target count; the multi-source transfer is essential for this particular balanced-group certificate. These cases may overlap other prior results; no novelty claim against all literature.

## 6. Executed evidence (not a substitute for proofs)

Python/NumPy/Numba, exact integer modular elimination. Run from this directory:

    python verify_F046.py
    python screen.py
    python fanin.py

Actual logs in verification.log and arithmetic.log. Eighteen direct ORIGINAL Jacobians (nine cases over each GF1009 and GF1013), 220 explicit cross-evaluation derivative-column identities. Uniform subabundant (5,6,4;r8) rank104/120 equals expected 104 in both fields; the other 16 reach full row rank. Examples (5,5,6;r11) rank150, (5,7,9;r17) rank315, (6,7,12;r22) rank504, (6,6,10;r18) rank360. (4,5,5;r9) has positive corank bound 2 in this orientation, but actual rank100/100, confirming the bound need not be sharp. Four larger reduced-system tests: all 24 slice systems of (12,14,24;r84), and 36 of (11,15,36;r99), both primes; corank sum zero in each. These are exact slice constraints from original derivatives, not full 4032/5940-row Jacobian computations. Six explicit family coordinate rectangle checks. No random retry was needed for the executed examples. Finite tests are regression checks; the general proof uses the polynomial rank argument above.

Arithmetic screen, 4<=a<=20,a<=b<=40,b<=c<=min(100,(a-1)(b-1)), 33,513 formats: cycle bound (2) zero in some orientation for 2,672, including 833 where c divides r0, and 857 where no axis divides r0. Among the 2,672, 384 do not pass the specific F034 disjoint-block arithmetic sufficient condition in any orientation (width n>=2, marks ceil(n*(ab-r)/s) between n and min(a,b), sum marks<=r). This is a comparison of sufficient criteria, NOT a count of newly solved mathematical problems. The m=1 fan-in criterion certifies 828 and perfect fan-in certifies 18, union adds 432 beyond the cycle criterion in this range. 1,528 perfect formats had the stated balanced nonintegral cycle obstruction. 1,560 checks of the unbounded m,T family arithmetic. All passed. The tests do not give a statistical probability of conjecture truth.

## 7. Remaining challenge and audit

The directed-transfer theorem deals with actual tensor-product factors and provides a simultaneous rank construction. It avoids the synchronized-curve obstruction of F045 and the assumption that all N_i are generic independent subspaces. It does not prove the existence of appropriate group sizes, transfer routing and rectangle allocations for every ordered critical triple. Positive residual bounds are not counterexamples to the conjecture. To generalize, investigate the independent cross evaluations available when the third-factor perturbation has several directed components within a source group, permitting finer sharing than whole source rectangles; genuine coupling and rank-one compatibility must be respected. No new Lean kernel acceptance or official PR modification. No priority claim. Original reference: Friedland, On the generic and typical ranks of 3-tensors, arXiv:0805.3777, Conjecture 5.1. Prior F045 code reformulation is compatible, but not needed for this proof. Repository ledger/index and F045 proof retrieval at start returned HTTP429; the prior conversation and verified local F045 package provided the research starting point. Record update attempted separately; do not claim remote success without a successful response/readback.
