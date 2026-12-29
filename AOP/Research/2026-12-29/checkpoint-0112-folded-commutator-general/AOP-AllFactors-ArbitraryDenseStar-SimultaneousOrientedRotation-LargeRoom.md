# Full simultaneous dense-star skew repair for substantial room by joint cubic derivative evaluation

Status: proposed mathematical proof, independent audit requested. This closes arbitrary j=c−1 dense-extra lower stars with an explicit room threshold (e.g. R≥100j² in the stated large-size regime), unlike the earlier arbitrary-j radial theorem which left all pair rotations. It treats genuine mixed γ, includes all pair interactions by one joint coefficient incidence, and does not use primitive divisibility. Small rooms (especially primitive R=0,1 at c4,j3) and other primitive slopes remain open.

## 1. Setup and strengthened radial gates for preceding oriented rotations

Use the notation and hypotheses of AOP-AllFactors-ArbitraryDenseStar-Leading-AllRadials-Reflexive-Proof.md: c=j+1,j≥2, other dimension sum L, product M, h, q=M−γ−t(L+c)−j, r=q+j=L−k, k≥0, R=L−(j+1)k−j(j+1) in [0,L+c). Keep M≥(L+c)^5,t≥e3,h≤L/(j+2), f=max(k,h), f+jk+j²−1≤L−3. In this note the useful room gates will be positive, not the perfect boundary. Q,C genuinely jointly general; K_i,B_i,H_i,s_i are actual other-slice jets, with arbitrary correlation permitted. The genuine leading quotient E has independent polar-kernel and symmetric evaluation columns of dimension jk+binom(j+1,2), as previously proved.

For each pair i<ℓ, write the true skew residual as T_{iℓ}(v_i,v_ℓ)=J_{iℓ}(v_i,v_ℓ)+J'_{iℓ}(v_i,v_ℓ), with respective bihomogeneous degrees (2,1),(1,2). The oriented piece is
J_{iℓ}(v_i,w)=dC_{v_i}(w)−P_Q(v_i,s_i P_{H_i}(v_i,w))−P_Q(w,s_ℓ H_ℓ(v_i)).
This is the exact bihomogeneous component of the true two-active-slice derivative formula. It is linear in moving w and quadratic in fixed v_i. We will prove independent classes of **all** oriented J_{iℓ}, together with all R_i, modulo E.

For u=1,...,j put
F_u=(u−1)k+u(u−1), m_u=r−F_u.
This is the dimension of all preceding constant leading columns on velocities 1,...,u−1 plus their radials and all their oriented pair rotations: (u−1)k+binom(u,2)+(u−1)+binom(u−1,2)=(u−1)k+u(u−1). Require the stronger radial gates
m_u H3dim >
F_u m_u+kr+(u−1)L+Lr+r H2dim
+(k+u−1)b_2+L+max_{d=1,2,3}(b_d+m_u b_{3−d}),         (Rad*_u)
where b_d=binom(L+d−1,d),b_0=1. These are the same uniform reflexive coefficient inequalities as Rad_u, replacing the preceding constant span dimension by F_u. Their proof is unchanged: F_u≤(j−1)k+j(j−1), so the same constant-quotient polar rankdrop estimate applies for arbitrary F of dimension F_u. In particular, once all previous columns are independent, the next actual radial is independent of the enlarged F and its new linear/quadratic columns, uniformly over arbitrary correlated aux. All true radial formulas are unchanged.

## 2. Independent derivative evaluation at many tuples: explicit monomial witness

Partition the original factor blocks into three disjoint groups with chart-coordinate sums d_A,d_B,d_C>0 (sum L). For a fixed u≥2 call p=u−1 the number of preceding velocities; put N_u=floor(d_A d_B/p) and require N_u≥1. Choose N_u tuples of p preceding velocities each, and d_C common test velocities w_m. There is a nonempty generic open where the scalar linear evaluation functionals on the mixed cubic space
C_form ↦ d(C_form)_{v_i^{(n)}}(w_m),
for 1≤n≤N_u,1≤i≤p,1≤m≤d_C,
are all linearly independent. To prove this, use the explicit special configuration: assign each pair (n,i) a unique pair of coordinate labels (a,b) with a in group A, b in group B, and set v_i^{(n)}=e_a+e_b. Use w_m=e_c for the distinct coordinates c of group C. Then the derivative evaluation is precisely the scalar coefficient of the mixed cubic monomial a b c (up to a fixed nonzero polarization normalization), with three distinct original factor blocks because the groups partition whole blocks. Such monomials are all different. This proves the independence by an exact evaluation minor. It is an open condition, so generic tuples in the full chart W can also be chosen, even though the special monomial witnesses themselves need not have all earlier rank conditions. For the r-component genuinely general C tuple, the joint derivative value vectors are therefore arbitrary independently at these tests (surjective linear coefficient evaluation), for each fixed tuple collection in that open.

Crucially the tests w_m are common to all N_u preceding tuples. This keeps the cost of allowing their cubic value vectors C(w_m) arbitrary to only d_C r, not N_u d_C r.

## 3. The simultaneous oriented rank repair

Induct on u. At u=1 the leading+radial independence follows from Rad*_1. Suppose for generic previous u−1 velocities all their leading, radial, and oriented rotation columns are independent. Fix such a generic previous tuple, and let F be their constant span, dimension F_u. For moving w=v_u, add its k+u−1 linear and one quadratic leading columns, and the corrected true cubic radial R_u(w). These are jointly independent modulo F at generic w by Rad*_u and the reflexive constant-quotient proof. Call their combined span with F the base V_base(w). It has dimension F_u+k+u+1.

It remains to add the p=u−1 new oriented rotation vectors J_{i,u}(v_i,w). Suppose for some fixed arbitrary correlated true K,H,s data their classes modulo V_base(w) are always dependent (generic failure in all previous velocities and w). In the quotient by V_base(w) their output dimension is
m_test=r−F_u−k−u−1.
The p new columns must fail rank p. The exact codimension of this determinantal failure for arbitrary p vectors in an m_test-dimensional vector space is
m_test−p+1 = r−F_u−k−2u+1 ≥ R+1.
The last inequality follows because the worst u=j has equality r−[(j−1)k+j(j−1)]−k−2j+1=R+1, and smaller u increase the left side.

We exclude global generic failure by evaluating at all N_u × d_C tests from §2 and one uniform parameter count. Fix generic Q in all earlier opens. The following data may be varied freely, enlarging all actual correlations:
- Global K_i, H_i, s_i for i≤u, at most u(kr+r H2dim+Lr) parameters.
- At each previous tuple n, the C-dependent constant preceding radials and oriented rotations: there are P_u=binom(u,2) such vectors. Permit all these r-vector constants to vary independently, costing N_u P_u r total. All other preceding F generators are fixed polar/symmetric evaluations of Q given the velocities and K. There is no arbitrary extra Grassmann-plane cost for F, which is explicitly generated by these known and freely allowed columns.
- The cubic evaluation vectors C(w_m) at the common test velocities, at most d_C r parameters. Then the tested current radial R_u(w_m) is fixed from these and the global aux. Even if these free values correlate with the derivative evaluations, treating them as independent aux enlarges the bad incidence; no actual independence is inferred.

At any fixed tuple collection with the joint derivative evaluation surjective, and fixed such aux values, each new oriented vector J_{i,u}(v_i^{(n)},w_m) is its independent derivative value vector of C shifted by a known correction. Thus its image in the corresponding base quotient is arbitrary, independently across every i,n,m. Restrict to data where the previous F and tested base V_base have their expected dimensions (this is a nonempty open on the true generic configurations under the induction and Rad*_u; restricting aux to this condition only strengthens the upper dimension bound). Rank failure at every test imposes codimension at least N_u d_C(R+1) in the C coefficient space, by surjectivity of all evaluation vectors and the ordinary independent determinantal codimension count.

Consequently impose the explicit room-count gate, for every u=2,...,j:
N_u d_C(R+1) >
N_u binom(u,2) r + d_C r + u(kr+r H2dim+Lr).           (Rot_u)
Then the bad C incidence after varying all global and local aux has image of codimension at least one for each fixed generic tuple collection. To make the generic-velocity conclusion fully uniform over arbitrary correlations, view the tuple collection and common test choices as another irreducible parameter space T. On its joint derivative-surjective open, the same fiber codimension holds for every T, so projecting the bad incidence to (C,T) gives a constructible set of dimension <dim(C)+dim(T). If some fixed C and actual correlated data were to fail at generic previous velocities and generic w, then for that data the previous F and tested base have full required ranks for generic T by induction and Rad*_u, while all tested J sets would fail; hence the bad set's T-fiber over this C contains a dense open. The set of such C has dimension <dim(C) by the fiber dimension theorem. Thus genuine generic C avoids every global failure; Q may also be included as a parameter since the same bounds apply for every Q in the earlier generic opens. This resolves the actual simultaneous new pair-column independence for generic common velocities, not merely the individual nonvanishing of each pair. By finite induction under all gates Rad*_u and Rot_u, all oriented pairs and all radials are jointly independent modulo the leading E at generic j velocities.

## 4. From oriented cubic pieces to actual true skew columns

The full true T_{iℓ} mixes its two degrees. Fix generic velocities v_i where all oriented J and E,R are jointly independent as just proved. Choose increasing nonnegative integers a_1<...<a_j and replace each velocity by η^{a_i}v_i. Each leading E column and radial R scales by its individual homogeneous power, which can be divided out for η≠0. The true T_{iℓ} with i<ℓ has exponents 2a_i+a_ℓ and a_i+2a_ℓ for its two pieces; dividing by η^{2a_i+a_ℓ} gives limit J_{iℓ}(v_i,v_ℓ) when η→0 since a_ℓ>a_i. Thus the complete leading+radial+true-skew list has a nonzero limiting determinant, so is independent at an actual sufficiently small nonzero η. Now use these actual rescaled velocities in the original genuine ε product-chart deformation. The normalized radial and skew relation columns are the real tangent derivatives and true value-line operations of the earlier proof; their jointly independent residual list gives an actual full expected lower tangent minor at ε≠0. This is a two-parameter legitimate specialization, not replacing true skew columns by independent arbitrary summands.

Therefore exact lower rank cγ+(ct+j)(L+c) is achieved. Upper rank c(t+1) fills grouped since r≤L<L+c. All ranks of this dense-star mixed state are nondefective.

## 5. Simple quantitative sufficient package

For arbitrary fixed j≥2, suppose h≤min(L/(j+2),L/12), L≥max((j+2)(j²+2),100(j+1),300), and R≥100 j² with R<L+c. Partition whole original blocks greedily into group A of sum first reaching L/4 (≤L/4+h≤L/3), then B similarly; C is the rest with sum≥L/3. Thus d_A,d_B,d_C≥L/4 and N_u≥L²/[32(j−1)] (the floor bound holds since product/(u−1)≥2). The leading gate f+jk+j²−1≤L−3 is automatic: if f=k use R≥0; else f+jk≤(j+1)h≤L−L/(j+2), and the L lower bound suffices.

For Rad*_u use m_u≥L/(j+1) (since at worst F_j, m_j=k+2j+R≥L/(j+1)); H3dim≥L³/24 by h≤L/4, H2dim≤L²/2, F_u m_u≤L²/4, r,k≤L, u−1≤L, b_2≤L²,b_3≤L³. RHS≤(5/2)L³+(17/4)L²+L, while LHS≥L⁴/[24(j+1)] and L≥100(j+1); strict. For Rot_u, divide its RHS by N_u d_C:
binom(u,2)r/d_C ≤2j(j−1),
r/N_u≤32(j−1)/L,
u(kr+rH2dim+Lr)/(N_u d_C) ≤64j(j−1)+256j(j−1)/L.
Their sum is <100j² for L≥300, so all Rot_u follow from the stated R gate.

Thus for arbitrarily many simultaneous extras in a dense chosen axis, all sufficiently large rooms (explicit threshold depending quadratically on j, not on ambient product M) are covered under these size/h conditions. This reduces the dense-star primitive near-perfect residual, in this bounded-factor regime, to finitely many room values R<100j² for each j. It does not bound j itself or eliminate these room values, and it does not cover general slopes c>j+1. No individual-format enumeration or arbitrary joint projection assumption is used.
