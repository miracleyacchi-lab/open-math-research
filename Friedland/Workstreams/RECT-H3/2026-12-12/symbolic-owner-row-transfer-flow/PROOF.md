# Exact external-first-arm rank by a single symbolic row-transfer flow
2026-12-12 JST. Target RECT-H3: `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3`, exact definition blob `e14cfa345c4ce68b585750a8d302e50e45d18b4e` (previously retrieved). Partial H3 theorem, not whole H3, no Lean or official checker/submission. This proof removes the finite exceptional-corner certificates from the preceding local theorem. It also treats an explicit range in which only one long-axis owner family is independent. The new local theorem is independent of the proposed complete RECT-H2 paper proof and does not rely on unproved generic tensor-rank assertions.

Previous related packages: `bf31783c174f6c4319b7ee917183337af0f89fb5` (mixed-column external-arm theorem and finite corners), `62536f33edc003c94e3602fc202161bb1fbdb4c0` (variable-dimensional gluing). The global comparison retains the two-dimensional local formula from `ff40a2eedf2dae4275bebe78dde27467fb47216f`, and actual supported gluing. Friedland arXiv:0805.3777 and Abo–Ottaviani–Peterson arXiv:math/0607191 provide context. No claim of novelty against all literature or all historical archives.

## 1. Statement
Let A,B,C be complex vector spaces of dimensions d,b,c. Choose m genuine full Segre affine tangents at (x_i,y_i,z_i), together with v additional A-arms A tensor y'_j tensor z'_j. All parameters are free except the specified ties within each tangent. If

    d>=3, d<=m<=min(b,c), v>=0,

then their generic span has dimension exactly

    min(dbc, m(d+b+c-2)+dv).                                      (1)

This is a purely symbolic proof for all d and m, including every residue of m modulo d. It needs no finite corner certificates.

More generally assume d>=3, d<=m<=b, c>=1 (c may be smaller than m). Define

    DM=(d-1)(c-1)-(m-1), DU=dc-m,
    qU=floor(DU/d), kU=c-qU=ceil(m/d), kapU=DU-d*qU,
    N=m*DM+(b-m)*kapU,
    Q=ceil(N/d), K=N-(d-1)*Q,
    kmin=ceil((m-1)/(d-1)).

A sufficient condition for the same exact rank (1), for every v, is

    DM>=0, DU>=0,
    Q<=m*(c-1-kmin), K>=DM.                                    (2)

We may interchange b and c before applying (2). These inequalities are a sufficient certificate, not a necessary condition for the actual rank. The proof below establishes the extension and then shows (2) is automatic when m<=min(b,c) after orienting b<=c.

## 2. Normalize one independent owner axis
On the nonempty open where the m vectors y_i are independent, normalize them to the first m coordinate vectors of B by an invertible linear transformation. A dual tensor becomes b row bilinear forms F_i on A tensor C. All rows obey

    F_i(x_j,z_j)=0 for j=1..m.

If i<=m the owned row also satisfies F_i(x_i,-)=0 and F_i(-,z_i)=0. These are exactly all three arms, not only some projected conditions. Thus for a marked row i the domain and output factors reduce to C/<z_i> and A/<x_i>, and there are m-1 scalar rank-one constraints. An unmarked row has all m rank-one constraints on A tensor C. For generic shared owner pairs the surviving dimensions are DM and DU under the nonnegativity assumptions, since generic rank-one vectors span every dimension up to the product dimension. This last assertion has a coordinate-pair witness and its nonzero minors give the generic rank. The required individual open conditions coexist in the same irreducible owner-pair space. Consequently the owner conormal has dimension

    D=m*DM+(b-m)*DU=dbc-m(d+b+c-2).

An actual external probe with y'=e_i and arbitrary z' gives the vector F_i(-,z'). Put q_i such probes on row i. For a marked row, let H_i=(A/<x_i>)^* of dimension h=d-1. Quotient C by z_i and its q_i probe vectors, giving a space of dimension k_i=c-1-q_i. For an unmarked row h=d and k_i=c-q_i. The surviving F_i is a bilinear form on these two factors, with m'=m-1 (marked) or m'=m (unmarked) independent rank-one scalar constraints when m'<=h*k_i. Its dimension is

    kap_i=h*k_i-m'.

This dimension assertion holds on a common nonempty open: choose the quotient vectors to be independent, then project all other owner pairs freely to the quotient and use the coordinate-pair witness. The base external map is onto H_i^(q_i) at a marked row and (A^*)^(q_i) at an unmarked row, by subtracting the residual dimension from DM or DU. In the full d-vector outputs the marked row has exactly q_i missing scalar directions, one test by x_i per probe. The unmarked row has none.

## 3. Transfer spaces on a single donor row
Fix donor row l, its base probes, and quotient factors of dimensions h,k_l. Its residual space K_l is the annihilator of the m' generic rank-one constraints, of dimension kap_l. For a marked receiver j different from l, the tests obtained by varying z' are the restrictions to K_l of x_j tensor arbitrary vectors of the C-quotient. Denote the resulting subspace of K_l^* by E_j. This uses the actual owner x_j, already present in the donor's scalar constraints. In particular E_j is not an independent freely chosen space.

For a subset I of distinct eligible receivers, with s=|I|<=h, the span of their projected x_j has generic dimension s. The raw sum of their test spaces in the ambient tensor product has dimension k_l*s. Exactly the s original rank-one constraints with indices in I lie in this raw sum; in the quotient by the raw sum, the other m'-s constraints are generic rank-one vectors in dimension k_l*(h-s). Their span has rank min(m'-s,k_l*(h-s)). This follows by fixing the receiver directions first and using coordinate-pair witnesses for the projected other directions. This argument is valid also when some projected constraints are forced into the same factor quotient; their second factors and remaining first factors vary freely. Subtract the original m'-dimensional constraint space. Therefore, on the common generic open,

    dim(sum_{j in I} E_j)
      = k_l*s+min(m'-s,k_l*(h-s))-m'
      = min(kap_l,(k_l-1)*s).                                  (3)

If s>=h the sum is all K_l^*, and the same formula holds: m'>=h (because m>=d), so kap_l<=h*(k_l-1). If k_l=1 then kap_l=0, so this boundary is harmless. The rank-one genericity statement for every I and l is a finite set of nonzero-minor conditions on the common parameter space, so all are simultaneously achievable.

It follows that n_{jl} tests from receiver j can be chosen independently on donor l whenever

    n_{jl}<=k_l-1, sum_j n_{jl}<=kap_l.                          (4)

Indeed the linear Hall condition for this multiset of spaces follows from (3). For clarity, the linear Hall lemma used here is elementary: a list of subspaces admits independent representatives if every sublist spans dimension at least its cardinality. Prove by induction on the list length. If a nonempty proper sublist has equality, choose independent representatives there by induction and quotient by their span; all quotient inequalities follow from those for the union with the tight sublist. Otherwise choose a nonzero representative for one space and quotient by its line; all proper inequalities were strict and lose at most one. This proves the assertion including repeated spaces. The test representatives are realized by actual free probe vectors z', because the map from C to each E_j is onto. For donor l, probe vectors on any receiver j!=l are independent of its own base probes. Thus the independent-test minor for that donor is nonzero in the full parameter space, without requiring the chosen witnesses for different donors to be numerically identical. The product of their minors and all base-rank minors is a nonzero polynomial after clearing chart denominators. All can therefore be chosen simultaneously at finite complex parameters.

## 4. Integer transfer flow and exact cuts
Fix either v0=ceil(D/d) or floor(D/d). Place qU probes on each of the b-m unmarked rows. The number on all marked rows is

    Q = v0-(b-m)*qU = ceil(N/d) or floor(N/d),
    N=m*DM+(b-m)*kapU.

Distribute Q as evenly as possible among marked rows, obtaining q_i. In (2), the ceiling bound ensures 0<=q_i<=c-1-kmin for both choices; hence k_i>=kmin and kap_i>=0. For unmarked rows the residual kapU is between 0 and d-1. Let K=sum kap_i=N-(d-1)*Q; the ceiling lower bound K>=DM also implies the floor version. The identity K-Q=D-d*v0 gives the exact amount of total base under/overabundance.

Use the following integer flow network. A source connects to each marked receiver j with capacity q_j. Receiver j connects to every donor row l!=j with capacity k_l-1. Every donor l connects to the sink with capacity kap_l. We claim a flow of value min(Q,K) always exists. It suffices to inspect the cut with a subset S of receivers on the source side, and each donor chosen on the cheaper side. Write s=|S|, Q_S=sum_{j in S}q_j. The cut capacity is

    Q-Q_S+C(S),
    C(S)=sum_l min(kap_l,(k_l-1)*(s-1_{l in S})).

For marked l, kap_l=(d-1)(k_l-1)-(m-d)<= (d-1)(k_l-1). For unmarked l, kapU<=d-1, and kU>=2 if m>d; if m=d then kapU=0. Thus the same upper bound holds for every row. If s<=d-1, termwise linear interpolation yields

    C(S)>=(s*K-sum_{l in S}kap_l)/(d-1).

Since kap_l=DM-(d-1)q_l on S, this is

    C(S)>=Q_S+s*(K-DM)/(d-1)>=Q_S.

If s>=d, even s-1>=d-1, so every donor term saturates and C(S)=K. All cuts have capacity at least min(Q,K), including the empty subset. The integer max-flow/min-cut theorem now gives the claimed integral flow n_{jl}. This proves (4) at each donor and uses at most q_j distinct probes per marked receiver.

## 5. Actual first-order lift (not an abstract independence assumption)
Use the probes from Section 2. Assign n_{jl} distinct probes of receiver j to donor l using the flow. Change only their actual y' factors from e_j to e_j+epsilon*e_l; z' and all owner factors stay unchanged. Unassigned probes remain supported on their base row. On the base kernel, the projected first-order equation of an assigned probe (j,l,z') in its own missing scalar output direction is

    F_l(x_j,z').

It depends only on donor l; unassigned outputs have derivative zero. By Section 3, each donor block of this induced kernel-to-cokernel map has independent rows of size sum_j n_{jl}. Its rank is the flow value min(Q,K). This remains true at a single common tuple because all needed minors have already been shown simultaneously nonzero. Base external rank is d*v0-Q. After a pivot block reduction of the base map, the Schur complement of that block has leading linear term the induced kernel-to-cokernel map. A minor of size equal to its rank has nonzero leading coefficient. Therefore at some finite nonzero epsilon the true external map has rank at least

    d*v0-Q+min(Q,K)=min(D,d*v0).

The dimension upper bound gives equality. This treats both floor and ceiling. At the floor witness all probe output rows are independent, so any prefix of fewer whole probes still has maximal rank; at the ceiling witness additional probes may be padded. Nonzero minors establish the same generic rank for every integer v. This proves (1) under (2).

## 6. Verify the gate symbolically for every m<=min(b,c)
Orient b<=c. Then c>=b>=m>=d>=3 and DM,DU>=0. Write kmin=ceil((m-1)/(d-1)). We have

    2m-2-d*kmin>=0.                                             (5)

For kmin=1, m=d, and (5) is d-2>=0. For kmin>=2, m-1 >= (kmin-1)(d-1)+1, so the left side of (5) is at least (d-2)(kmin-2)>=0. Consequently

    d*(c-1-kmin)-DM = c+m-2-d*kmin >= c-m.

Because kapU<=d-1<m+1 and b<=c,

    (b-m)*kapU<=m*(c-m)<=m*(d*(c-1-kmin)-DM).

Thus N<=d*m*(c-1-kmin), which proves the ceiling bound on Q. It remains to show K>=DM. If m=d then kapU=0 and N=d*DM, giving K=DM. If m=d+1 and c=m, then also b=m, DM=d(d-2), and N is divisible by d; K=N/d>=DM. In every other case with m>d,

    (m-d)*DM >= (d-1)^2.

Indeed when m>=d+2, DM>=(d-2)(m-1) and 2(d-2)(d+1)>=(d-1)^2 for d>=3. When m=d+1,c>=m+1, DM>=d(d-2)+(d-1)>=(d-1)^2. Hence

    K=N-(d-1)*ceil(N/d)
     >= N/d-(d-1)^2/d >= DM.

All hypotheses of (2) now hold without any dependence on the residue of m modulo d, or on a finite dimension cutoff. This completes the symbolic theorem for all d<=m<=min(b,c).

## 7. Complementary exact small-owner formula
For completeness, if 0<=m<d and m<=min(b,c), there is a different exact rank formula (in general not the naive dimension upper bound). Normalize all three independent owner families to coordinate vectors. For a first-coordinate slice belonging to one of the m owners, the scalar residual support has size P=(b-1)(c-1)-(m-1). For each other first-coordinate slice its size is R=bc-m. A generic rank-one probe evaluation on any such coordinate support has rank min(v,support size): choose distinct coordinate-pair probes for a witness and use nonzero minors on the common probe space. Every vector probe evaluates each first-coordinate slice separately. Thus exact conormal dimension after v probes is

    m*[P-v]_+ + (d-m)*[R-v]_+.

For m=0 omit the first term. This shows why extending the simple expected formula down to arbitrary m<d would be incorrect. It is not used to claim additional H3 coverage below.

## 8. Application to the exact RECT-H3 target
Use the actual supported outer-axis allocation in `bf31783c174f6c4319b7ee917183337af0f89fb5`. For a format (a,b,c), r=ceil(abc/(a+b+c-2)), L=a+b-2, E=ab-r, sigma=rL-cE. In a third-axis block of width t, the local problem after permutation is (d,b_local,c_local)=(t,a,b), with p owners and r-p external first arms. Budget pL>=tE is precisely the condition that the naive dimension bound is filled. For t>=3, p>=t, the local theorem now certifies every p<=min(a,b), with arbitrary t, and also p>min(a,b) whenever (2) holds after orienting the independent owner axis. For t=2 retain the previous exact two-plane formula for p<=min(a,b) from `ff40a2eedf2dae4275bebe78dde27467fb47216f`; no new d=2 theorem is assumed.

Choose p_t=ceil(tE/L) for every valid local width. If nonnegative integer multiplicities k_t satisfy sum t*k_t=c and sum p_t*k_t<=r, allocate disjoint owner sets to these blocks. Any spare labels can be upgraded to owners (monotonicity). Keep the first/second factors common across all blocks. For each block, its full-span minor is nonzero on the same globally supported parameter space: local relevant factors are the restrictions of the free global factors, and a tuple witnessing one block extends to that space. The product of these nonzero polynomials is nonzero. Thus the actual original tangent is full. This is only sufficient, and may be used after any axis permutation. Equivalently, a finite width DP compares sum (L*p_t-tE) with sigma. The DP is a way to apply the symbolic local theorem, not the proof of the theorem. The maximal literal original tangent minor has degree<=2abc. Repeated univariate root bounds yield fixed integer factors on {0,...,2abc}, with all factor choices before the universal target tensor, exactly as required by the official bounded formulation.

In particular for perfect budget let r/c=P/T in lowest terms. If 2<=T<=P<=min(a,b), choosing c/T identical blocks works with no bound on T. The prior theorem only certified T<=6 without a multiple-of-T assumption. Example (8,8,42), r=48: six blocks with t=7,p=8; each 7x8x8 local tangent is full at 8 owners and 40 external arms (8*(7+8+8-2)=168, 7*40=280, total448). Thus the original 2688-dimensional tangent is full. The adjacent perfect-largest-coprime theorem remains available as before; not counted as new format coverage.

In the selected finite comparison a=4..16, a<=b<=40, b<c<(a-1)(b-1), there are 74295 formats, including 2821 perfect. For the same three orientations, using only p_t, the restricted width<=6 gate from the preceding package covers16954, arbitrary-width theorem with p_t<=min covers25657, and adding (2) covers41375. Perfect counts respectively1561,1697,2248. New counts are relative only to this gate, not to every previous result. The formula (2) was tested at the ceiling because the floor follows automatically. All arithmetic is exact. Shapes outside the sufficient gate may satisfy other known theorems; they are not counterexamples. In particular this work does not prove whole H3, does not classify all overowned local forms (m>both long dimensions, or outside (2)), and does not remove the global rounding obstruction of independent support blocks.

See gate.py, check.py, global_check.py, their logs, and VERIFICATION.md for exact deterministic finite controls. The main theorem and its unbounded range use the cut proof, not the finite computations. No Lean verification or official submission.
