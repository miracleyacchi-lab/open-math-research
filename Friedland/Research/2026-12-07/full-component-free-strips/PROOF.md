# Full-component width-two interpolation and one-free-strip mixed theorem

2026-12-07. M (paper proof), C (exact computational checks), P (arithmetic Lean candidate). Original assigned target Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2 remains open. Start main 65bee6fd98da973b14c42eecf751ac1ca5edb95a, ledger 7a4fdc4c785f8d13113191c5d0dd3dcc34d85f1d. Read prior integrated even closure 9ef72524ab34e44ab1cfb7e3a3a7800d329aaac3, odd partial 3720446697855750bc81b038bff530656a2516e7, mixed map 7d9d064abb36bfc977532c113f6e95a480fb041f. New theorem uses a single full first-factor basis per head block, not the previous paired/exceptional split.

## Exact partial theorem

Let a>=2,h,g>=1,q>=1,k>=0; b=h+2q,c=g+2q. In each two-wide head block use a pure points with first vectors X_j a basis, long factors (u_j,1,lambda_j),(v_j,1,mu_j) supported on that head plus the h- and g-dimensional cores U,V. Use all pure arms and only first arms of k core marks. Bases, slopes and tails vary independently. With ell=a-2-h-g and positive parts, the exact generic partial conormal dimension is

    delta = a( [hg-k-q[ell]_+]_+ + q[-ell]_+ ).

Indeed own long arms identify the scalar slice F_j=F(X_j,-,-) on the core and strip unknowns c_j,P_j in V*,Q_j in U*. Radial at i!=j gives the literal quotient equation
    c_j dl dm + dl P_j(dv) + dm Q_j(du) + F_j(du,dv)=0,
where dl=lambda_i-lambda_j, dm=mu_i-mu_j, du=u_i-u_j,dv=v_i-v_j.
For ell>=0, set j's tails zero, one external point's tails zero (fix c), h+g external points' tails singly a basis vector (fix strips), remaining ell actual products give independent core evaluations until saturation across q blocks and k marks. For each scalar this is a nonzero minor witness on the common parameter space with the same coordinate first basis in every block; the nonempty opens intersect, and the resulting local rank minor extends to varying bases. Count gives matching lower bound. For ell<0, a-1 of the independent strip probes give full row rank and -ell free scalar strip variables per block with no restriction on the core. Mark products have rank min(k,hg).

Off-diagonal head (p,s) has four A* coefficients w00,w01,w10,w11. Pure long arms give, homogeneously, w00+L_p w10=0,w01+L_p w11=0,w00+M_s w01=0,w10+M_s w11=0; tails merely change RHS. L_p is diagonal in the evaluation coordinates of block p with slopes lambda, M_s analogous with mu. Elimination gives [L_p,M_s]w11=0. An invertible commutator exists for every a>=2: a distinct diagonal and a cyclic shift (diagonalizable with distinct roots of unity), whose commutator is an invertible weighted shift. Every ordered cross-block determinant is thus a nonempty open in the unrestricted actual factor space; intersect with the local rank open. All off-diagonal head entries uniquely reconstructed. This proves the formula.

## One free mode per scalar: h+g=a-1

Assume h,g>=2. A warning: if lambda_j=mu_j in a block, dividing radial by the common slope difference gives the same one-dimensional homogeneous (c,P,Q) space for all j when rank maximal. At each mark the four head rows on free modes then factor through two common head-slope rows, so 2k<a prevents full span in this specialization. Independent slope lists are used below.

Index pure points 0, I (h indices), J (g indices). Anchor 0 has zero tails, I has (u_i,0) with u_i a basis, J has (0,v_i) with v_i a basis. Distinct slopes. The exact solution with free c_j is
    j=0 or j in I: Q_j(u_i)=c_j(lambda_0-lambda_i)
    j=0 or j in J: P_j(v_l)=c_j(mu_0-mu_l)
    j in I: P_j(v_l)=c_j(mu_l-mu_j)(lambda_0-lambda_l)/(lambda_l-lambda_j)+F_j(u_j,v_l)/(lambda_l-lambda_j)
    j in J: Q_j(u_i)=c_j(lambda_i-lambda_j)(mu_0-mu_i)/(mu_i-mu_j)+F_j(u_i,v_j)/(mu_i-mu_j).
Let P^0,Q^0 denote c-coefficients. Mark (x,y,z) has xi_j coordinates of x in the actual first basis. Its homogeneous head column for c_j is xi_j times
    C_j=(-lambda_j P^0_j(z),P^0_j(z),-mu_j Q^0_j(y),Q^0_j(y)).
Its inhomogeneous column is xi_j times zero for anchor; for j in I it is
    sum_l z_l F_j(u_j,v_l)(-lambda_l,1,0,0)/(lambda_l-lambda_j),
and for j in J it is
    sum_i y_i F_j(u_i,v_j)(0,0,-mu_i,1)/(mu_i-mu_j).
The core-tail corrections -F_j(u_j,z) and -F_j(y,v_j) are included in these expressions. The actual mark factors are shared across blocks.

## Joint free-mode injection and arbitrary core separation

Suppose 1<=k<=min(h,g). Partition the a indices into k_*<=k groups, one {0,I,J} triple, all others size 2..4 with both types and at most 3 of each. Fix k independent first mark factors and k distinct diagonal core products. Choose actual first bases in each block whose vectors in group l sum to fixed x_l (l<=k_*). The allowed bases form a nonempty open in an affine linear space because the sums are independent. Mark xi is precisely 1 on its group and 0 elsewhere. Ignore extra marks in head rows.

Homogeneous columns within each group independent: 2I+2J witness uses anchor and four slopes lambda=(0,1,2,3,4),mu=(0,2,5,9,4), I={1,2},J={3,4}, y=u_1,z=v_1 (J index3): det162. Smaller nonanchor mixed groups are subsets of a 2+2 witness. 3I+1J use spare J, lambda=(0,1,2,3,4,5),mu=(0,2,5,9,4,7), I={1,2,3},J={4,5}, y=u_3,z=v_5, group1,2,3,4: det1920. 1I+3J use spare I, same slopes, I={1,2},J={3,4,5}, y=u_2,z=v_5, group1,3,4,5: det34615/16. Unused slopes freely chosen distinct. Fixed nonzero mark vectors can be represented as indicated by choosing core bases. Each witness supplies a nonempty open in the common irreducible bases/slopes space.

For the anchor triple use first five-index slopes, group0,2,4, mark y=u_1,z=v_1+v_2 (J indices3,4). On scalar G with G(u_2,v_1)=1,G(u_2,v_2)=-1, other entries zero, the determinant of homogeneous columns C_0,C_2,C_4 followed by the I inhomogeneous column at j=2 equals 104. Thus the residual U-functional has a nonzero corner modulo mark lines: G(y,-)=G(-,z)=0. The functional's orbit under transformations fixing y,z spans U tensor V. Indeed independent sign scalings isolate its nonzero corner; diagonal coordinate scalings/permutations span all corner basis tensors; shears by y or z produce wing and radial tensors. Thus some transformed witness separates any nonzero scalar G' with G'(y,z)=0. This is an actual basis transformation, not arbitrary independently chosen residual planes.

For any nonzero core F satisfying the marked radial equations, choose w with F(w,-,-)!=0, use a transformed witness so L_U(F(w))!=0. The anchor triple's residual determinant equation has inhomogeneous expression L_U(F(X_U))+L_V(F(X_V)), because the anchor contributes zero. X_U,X_V vary independently in the affine space with fixed group sums (the anchor determined by its sum); the basis condition is open. The expression is not identically zero, so some actual block excludes F. Its target determinant and every group's homogeneous rank minor define nonempty opens of the same irreducible parameter space and coexist. Hence there is at least one new genuine core equation whenever core kernel nonzero, while all a free modes inject.

## Full-span theorem and exact expected budget

The k fixed marks including core long arms leave D=a*h*g-k*(2*a-3) core dimensions: k radial cells in each first coordinate, plus h+g-2 independent row/col constraints in each marked first coordinate, since all diagonal products distinct and first mark vectors independent. Choose q>=D blocks successively, each decreasing the remaining core kernel at least one by the actual separation above. All strip modes inject, extra blocks use the homogeneous witness. A nonzero local/core/head mixed minor holds on unrestricted actual factor space with fixed marks; intersect with the cross-commutator opens. Thus full original tangent span at r=aq+k for every q>=D with stated partition/mark assumptions. Exact expected r=aq+ceil(a(hg+q)/(4q+2a-3)); equality iff 0<=(4k-a)q-D<4q+2a-3. This also handles strict rectangles. Nonzero literal Jacobian minor has degree at most 2abc and yields exact bounded integer factors via the grid {0,...,2abc} root-bound argument.

Odd square a=2h+1,m=h+2q: group condition with k_*=ceil(a/4) by anchor triple, remaining 2+2 groups, possibly one 1+1. For k=k_*,q>=D yields expected rank. h odd: 4k_*-a=1 so q>=D is precisely the last plateau for this parity. h even: slack3, last plateau begins ceil(D/3), proof only q>=D; numerical equality at ceil(D/3) not promoted. Previous universal grid tail M=(a-2)(a(a-2)-1)/2. h even: h+2D=M-(2a-3). h odd>=3: h+2D=M, but k=k_*+1<=h applies for D-(4h-1)<=q<D, where ceiling correction equals k_*+1. Hence for that parity full rank from M-(4a-6). Comparison to the prior universal tail only, not claimed novel relative to all earlier seeds. Arbitrary odd pre-tail, other parity via this method, and general rectangles remain open. Next: joint three-row separation on h even, two/three free modes for opposite parity, and actual coupled pre-tail geometry.

Evidence: exact rational determinants 162,104,1920,34615/16. At primes1009/1013, 24 literal partial vs reduced and predicted ranks, 10 structured reduced mixed full core sequences, 8 literal full-arm vs reduced comparisons (4 positive full span, 4 positive corank controls). Large structured sequences do not test all cross-block determinants or dense original Jacobians. Two full-suite runs interrupted; missing tests completed separately. No local Lean/lake; only signed arithmetic candidate, no geometry formalized or official checker/submission. Local full PROOF.md SHA256 447b54ab1cebfa54b9776b45bb6ff3fe7f72bbe808661c265c930928772c7b1c (remote condensed). References Friedland arXiv:0805.3777 and FormalConjectures exact original statement. No literature priority claim.
