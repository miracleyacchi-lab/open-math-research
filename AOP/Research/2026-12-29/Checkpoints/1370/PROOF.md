# Symbolic p=2 packet for every denominator L>=3, all integer parts by actual lift
2027-01-02 JST. Exact algebraic proof candidate, no numerical determinant. Generalizes previously independently passed fixed 7/5 interior certificate to ALL 1+2/L local ratios, then all q+2/L. Two actual row-packet proofs: nonowner recurrence plus one genuine monomial leakage, special ALL-radial conormal Fourier dual. Peer pending.

Let L>=3,m=L+2, source augmented owner width s=a+1=Ld+rho>=L (d>=1,0<=rho<L). Select m actual source ordinary labels in local coordinate/star chart; retained target row quotient floor/ceil(ms/L)<=b. Actual ordinary derivative coefficient after row quotient and same-owner radial elimination is
 F_{i,h}(l)=v_{h,l}[(1-epsilon)(lambda_i-lambda_l)t_i/(t_l-t_i)-epsilon(lambda_i-mu_h)]
for l!=i, tensor SAME actual y_i over L last axes. Own row i set0 by radial. All core rank conditions as accepted Cauchy proof. Intrinsic per-owner relabeling permits testing arbitrary selected physical labels. Use one special row packet m rows (all m selected radial labels) with L−1 extra families, d−1 full nonowner packets m rows each with L families, and leftover rho families on floor/ceil(m rho/L) nonowner rows. Disjoint physical v supports. Need exact rank per packet via common nonempty rank opens.

## Nonowner packet: literal polynomial recurrence
In a nonowner packet no selected radial row is present. Choose distinct nonzero actual source selected slopes t_i (i=1..m), distinct nonzero nonowner row slopes t_l disjoint, lambda_i=t_i^2 and lambda_l=t_l^2, epsilon not0,1. Set y_i=(1,t_i,...,t_i^{L−1}) in L actual last axes. Write M_h=epsilon mu_h, nu=epsilon−1!=0. Actual derivative row factor simplifies EXACTLY to
  v_{h,l}[ M_h−t_i^2+nu t_i t_l ].
For each family h its m owner columns are evaluations at m distinct t_i of vector polynomial degree at most L+1=m−1. Invertible owner Vandermonde transform gives coefficient unknowns c_{h,d}, d=0..L+1. Output at last j=0..L−1 across physical rows:
 sum_h v_{h,l}[M_h c_{h,j}−c_{h,j+2}+nu t_l c_{h,j+1}].
Choose each v_h(l)=t_l^{n_h}, with exponents in consecutive runs; if all degrees <=r0−1 for r0 actual physical rows, invertible row Vandermonde identifies outputs with polynomial coefficients (row nodes distinct). No assumption of arbitrary input coefficient directions; both Vandermonde transformations are true invertible matrices.

A run of ℓ consecutive family exponents occupies ℓ+1 output row exponents, with kernel recurrence, for j=0..L−1,
 c_{k,j+2}=M_k c_{k,j}+nu c_{k−1,j+1}, k=1..ℓ, c_0=0;
 boundary c_{ℓ,j+1}=0.
The recurrence solution before boundary has dimension 2ℓ (initial c_{k,0},c_{k,1}). Choose all M_k distinct nonzero within run; alpha_{k,±}=±sqrt(M_k) distinct. Exact modes:
 a mode alpha originating at family k propagates to family l>=k with coefficient multiplier
 prod_{r=k+1}^l [nu alpha/(alpha^2−M_r)]
 and sequence alpha^d, absent from preceding families. These 2ℓ modes independent by triangular first family participation; dimension count full solutions. At final family ℓ all multipliers nonzero. Thus L boundary evaluations d=1..L have rank min(L,2ℓ) by ordinary Vandermonde. Entire run rank maximal: kernel max(0,2ℓ−L), coker max(0,L−2ℓ).

If L even, full nonowner packet use two disjoint runs length L/2, each occupies L/2+1 rows; total m=L+2 rows. Each run square perfect, done.

If L odd, use long run ℓ+=(L+1)/2 and short ℓ−=(L−1)/2 occupying m rows total, with exponents 0..ℓ+−1 then ℓ++1..L. Long kernel1, short coker1. Leak one selected long family monomial by adding eta times the monomial exponent of last short family to its ACTUAL v_h vector (same physical extra product, same across owner columns). At eta0 source long relation c. Contribution of leakage to short last-family row exponent and following row equals its own long recurrence operator with M_h. Modulo actual short columns of last family with SAME coefficient sequence c_h,d, this is only row forcing (M_h−M_s)c_{h,j} at last short family's recurrence rows, M_s its own rate. This is exact subtraction in image, not arbitrary transfer.

Compute induced short coker. In odd L short boundary functional has polynomial
 Q(z)=sum_{d=1}^L ell_d z^d = z prod_{k=1}^{ℓ−}(z^2−M_{short,k})
(up to scale), annihilating its homogeneous modes ±sqrt M_short. A forcing α^j with α^2 distinct from M_s has particular final short sequence α^d/(α^2−M_s), so coker pairing is Q(α)/(α^2−M_s); sign irrelevant. For leakage from long family h and its long kernel modes, multiply by M_h−M_s.

Long final sequence has L+1 distinct exponential modes α (± pairs) with coefficients B_α nonzero in its unique boundary relation, B_α proportional 1/(α P'(α)), P(z)=prod_{long}(z^2−M_k) even. Hence B_{−α}=B_α. At earlier long family h, all mode coefficients present for origins k<=h are nonzero and ratio between −α and α is (−1)^{ℓ+−h}, by propagation product parity.
- If ℓ+ even, leak first long family h=1. Its sole pair coefficients opposite; α²=M_h, forcing denominator cancels M_h−M_s. Q is odd nonzero at this α (choose short rates distinct from its squared value), so sum of opposite-coefficient contributions nonzero.
- If ℓ+ odd, leak second long family h=2. Then ℓ+>=3,L>=5, short length>=2. Its two pairs from long rates M_1,M_2 each opposite-coefficient. Choose one short rate OTHER than final M_s equal M_2 (within short still distinct, none other equal M_1). In paired coker response the α²−M_s denominator cancels that factor of Q, and remaining product vanishes for pair α²=M_2 but not M_1. Thus first pair gives nonzero, since M_h=M_2 distinct M_s. Equality across different runs is allowed (their homogeneous recurrences separate); can perturb it, nonzero persists.

Therefore actual first-order leakage maps true long kernel nontrivially to true short coker. Old packet square rank deficiency1, ordinary pivot-Schur gives full rank at finite nonzero eta. All v_h still independent (distinct leading monomial basis; leakage to another existing monomial triangular). This proves exact symbolic full nonowner row packet for every L>=3.

## Leftover nonowner packets
rho families, m=L+2 selected owners. For r0=floor/ceil(m rho/L)=rho+floor/ceil(2rho/L):
- r0=rho: each family v supported one different actual physical row, all m owner y_i Vandermonde span L (nonzero derivative factors generic); every row full, maximal row rank.
- r0=rho+1: use single run length rho on rho+1 exponents; recurrence proof maximal rank regardless 2rho vs L.
- r0=rho+2: split into two runs floor(rho/2),ceil(rho/2) (rho>=2), each <=floor(L/2) because rho<=L−1, so both independent. Exact max column rank.
All actual t row nodes distinct nonzero and v independent. No finite numerical test here.

## Special packet of ALL m selected radial rows: direct conormal/Fourier construction
Here s=L, a=L−1, r=m=L+2. Over algebraically closed characteristic0 choose distinct t_i all m-th roots of unity. Set lambda_i=t_i², all mu_h=0, epsilon not0,1, choose c=1−epsilon generic with (−c)^m!=1. Source v_h basis of V=kernel of 3×m matrix W with rows (1),(t_l^{n1}),(t_l^{n2}), n1=floor(m/3),n2=floor(2m/3) distinct positive <m. Thus dim V=m−3=L−1, actual independent source extra vectors. Target row quotient retains exactly selected m ordinary rows. Opposite pure-star deletion realizes it. Each ordinary owner's augmented row space
 L_i=K e_i + diag(F_i)V, F_i(l)=−t_i²[1+c(t_l/t_i)], l!=i;
own row arbitrary. Generic F_i(l) all nonzero; since e_i not in V (W_i nonzero), dim L_i=L. All actual radial columns included.

Its conormal N_i has dimension2: normal x_i=0, D_{F_i}x in row(W), with ith coordinate0. A basis, after nonzero own scalar scaling, consists of row vectors indexed l with values
 (z^{n_h}−1)/(1+c z), z=t_l/t_i, h=1,2
(includes own row zero). This follows directly from row(W) vectors w_h−t_i^{n_h}w_0, then divide F_i. No hypothetical normal directions.

Choose actual last projection matrix Y of rank L with kernel Z spanned by two vectors (t_i^u1),(t_i^u2), u1=0,u2=floor(m/2). For example take any basis of annihilator of these columns as Y rows (Fourier characters outside negative frequencies); physical y_i its column. Coker dual of augmented map sum L_i tensor y_i consists exactly of tuples n_i∈N_i with relation equations sum_i t_i^{u_j} n_i=0,j=1,2: a functional on row-space tensor last axes is linear map f:Y-space→row-dual, with f(y_i)∈N_i, and the only y relations are these two, so correspondence exact. Hence show square normal matrix of size 2m, with columns each n basis tensor (t_i^{u1},t_i^{u2}), is nonsingular.

On cyclic roots, inverse of 1+c z is geometric polynomial mod z^m−1, coefficients d_k=(-c)^k/(1−(-c)^m) all nonzero. Coefficient of (z^n−1)/(1+c z) at k, after divide d_k, equals
 A_n=(-c)^{m−n}−1 if k<n, B_n=(-c)^{−n}−1 if k>=n.
Fourier row and owner transforms decompose normal square matrix into m sectors w modm: in sector w, 2×2 matrix uses row frequency k_j=u_j−w modm and columns h1,h2, with these coefficient entries (row scales d_k). Indeed row monomial z^k=(t_l/t_i)^k times relation t_i^{u_j} gives owner character t_i^{u_j−k}. Owner column transform selects w exactly, then each relation-axis j has unique row k_j. These are invertible discrete Fourier transforms and scalar scalings.

Row types across k intervals [0,n1−1],[n1,n2−1],[n2,m−1] are R0=(A1,A2),R1=(B1,A2),R2=(B1,B2). Any two distinct types linearly independent for generic c: adjacent differences one coordinate, all A/B nonzero; first/last determinant equal nonzero sign times ((−c)^m−1)((−c)^{-n2}−(−c)^{-n1}). Each interval length<=ceil(m/3)<=floor(m/2) for m>=5. Frequencies k1,k2 differ cyclically by floor(m/2), so cannot lie in same linear interval (max internal difference length−1). Thus every sector invertible, normal matrix full, augmented true coker zero. Original augmented matrix square mL, hence full rank. This is direct exact Fourier proof with actual physical ordinary source/tangent marks, includes all radials.

## Combine actual packets and q-lift
Special and nonowner witnesses may choose differing physical t/lambda/mu/Y specializations, but each establishes nonempty rank-open on common irreducible actual parameters with disjoint v supports and common original owner mark/rate and common Y. Intersect finitely many such opens; choose ordinary slopes distinct globally, all source extra vectors independent, Y rank L. Each packet independent physical row support, combined matrix block direct sum, maximal rank min(ms,Lr0). Actual pure-star row projection/retention extends other r, true source last lifts as prior. Thus local exact maximal rank ratio 1+2/L for EVERY L>=3,s>=L and sufficient b. Apply symbolic Q-LIFT.md SHA24a136745fd5626c746df0de035881a7511d0cd90cedf55b7d96a1970a350c5b to ALL m=qL+2 with q>=1, no numerical certificates for any denominator. Global literal adjacent ranks can be addressed by prior arithmetic, with smaller final fractions p'<=2 (p'0 integer,p'1 endpoint,p'2 same theorem at denominator< L, if p'=l integer). Perfect arbitrary A also earlier. No universal arbitrary p, no Lean.
