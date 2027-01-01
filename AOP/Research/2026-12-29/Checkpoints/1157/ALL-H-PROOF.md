# Actual projective-frame h+1 common product Vandermonde theorem, all widths

2027-01-01 JST. New fully symbolic exact marked rank at low quotient t/h=1+1/h for EVERY integer h>=2. This addendum supersedes only the narrower congruence-scope of /tmp/aop-projective-frame-reciprocal-vandermonde-20270101.PFayyc/PROOF.md (SHA256 8f575e3c83e567225d980ba12e737d5012efa022963250ce17d3d639c99d3238); no source overwrite and no finite tensor seeds. Uses nonreciprocal product points, not generic unconstrained MDS assumption. No full AOP, no Lean claim. Independent mathematical review requested.

## 1. The actual marked theorem and common kernel

Let h>=2, n=h+1. Format (h,n,n), t=n ordinary actual tangents and u>=0 literal first-axis radial auxiliary fibers (zero other auxiliary counts). Actual generic affine rank is
   min(h*n^2, n*(h+2*n-2)+h*u).
Put u0=n(h-2), P=n(n-1), H=P-u0=2n.

Index n owners by i=0,...,h, choose actual first-axis vectors x_i=e_i (i=1,...,h), x0=ones, and core vectors y_i=e_i,z_i=e_i. Literal ordinary conormal vanishes on diagonal (i,i) in every first component. For component k>=1 the ordinary other arms of owner k delete row and col k. The other arms of owner0 delete row and col0 in the SUM of the h components. These are exactly the arms of actual physical marks.

Choose nonzero parameters alpha_i,beta_j such that all xi_ij=alpha_i*beta_j (i!=j) are mutually distinct. This is nonempty Zariski open: for two different ordered pairs, equality of their two formal product monomials in independent alpha,beta variables is a proper polynomial condition. Let the u0 actual pure-core pairs indexed s=0,...,u0-1 have coordinates y_i=alpha_i^s and z_j=beta_j^s. The h first components share exactly the same Vandermonde scalar equations on Omega={(i,j): i!=j}:
   sum_(i,j in Omega) v_ij xi_ij^s=0.
The actual scalar kernel K has dimension H=2n by ordinary Vandermonde (including u0=0). For each owner define K_i=K restricted to values zero on row i and col i. Actual marked conormal vanishes if K_0,...,K_h are in direct sum: it consists of v_k in K_k for k>=1 with sum in K0.

Put w_e=1/prod_(f!=e)(xi_e-xi_f). Lagrange interpolation gives an actual isomorphism polynomials deg<H -> K, P -> (w_e P(xi_e))_e: for all s<u0, degree(X^s P)<=P_count-2, hence the coefficient of degree P_count-1 in its interpolant is sum w_e xi_e^s P(xi_e)=0. Injective since deg<H<=P_count and all P_count points distinct; dimensions agree. Under this isomorphism K_i corresponds to exactly the polynomials of degree<H divisible by
   F_i(X)=prod_(j!=i)(X-alpha_i beta_j)(X-alpha_j beta_i),
a monic polynomial of degree 2n-2. Each K_i corresponds to span{F_i,X F_i}. It therefore suffices to show the coefficient determinant of all 2n polynomials {F_i,XF_i} in the degree <=2n-1 polynomial space is not identically zero as polynomial in alpha,beta. Subsequent two specializations prove this; the specializations may have repeated products, but the polynomial determinant nonzero open intersects the nonzero distinct-product parameter open. Only on that intersection do we use the Lagrange isomorphism. This is genuine product-grid realizability.

## 2. Odd n (all even h): elementary partial fractions

Take alpha_i=beta_i=r_i running through all n-th roots of unity in C. Since n odd, zeta_i=r_i^2 are distinct. Every row and column has the same full root set of the equation X^n=1, omitting precisely its diagonal zeta_i. Consequently
   F_i(X)=((X^n-1)/(X-zeta_i))^2.
Suppose sum_i L_i(X) F_i(X)=0 where each L_i is linear (deg<=1). Divide by (X^n-1)^2 in the rational function field. For each i the only term with possible poles at zeta_i is L_i(X)/(X-zeta_i)^2; its principal part is zero iff L_i(zeta_i)=L_i'(zeta_i)=0. Thus all L_i=0. Independence proven, including n=5 where the prior reciprocal squared-distance Fourier specialization had a zero coefficient. No actual rank inference from that prior specialization failure.

## 3. Even n (all odd h): one extra point with exact two-by-two residual

Write n=m+1 with m odd >=3. Take alpha_i=beta_i=r_i, all m-th roots of unity (i=1,...,m), and alpha_*=beta_*=T, a variable. Put zeta_i=r_i^2 (distinct), Q(X)=X^m-1, Delta=1-T^m. Then
   F_i/Q^2 = (X-Tr_i)^2/(X-zeta_i)^2,     i=1,...,m,
   F_*/Q^2 = (X^m-T^m)^2/Q^2 = (1+Delta/Q)^2.
These identities are the literal product-grid factors of §1, not independently chosen polynomials. Work over C(T); denominators d_i=zeta_i-Tr_i nonzero. Suppose sum L_i F_i + L_* F_*=0, with L_*=a+bX and L_i=a_i+b_iX (coefficients may be in C(T)). Divide by Q^2.

At X=zeta_i, the principal part of F_*/Q^2 is A_i/(X-zeta_i)^2+B_i/(X-zeta_i), where
   A_i=Delta^2*zeta_i^2/m^2,
   B_i=zeta_i*(2m*Delta-(m-1)*Delta^2)/m^2.
Indeed Q'(zeta_i)=m/zeta_i, Q''(zeta_i)/2=m(m-1)/(2 zeta_i^2); direct two-term inverse expansion yields A_i,B_i. Other old terms j!=i are regular. Writing V_i=L_i(zeta_i), the old-i principal coefficients are d_i^2 V_i and d_i^2 b_i+2 d_i V_i. Hence define
   gamma_i=A_i/d_i^2,
   eta_i=(2 A_i/d_i-B_i)/d_i^2.
The unique old linear coefficients forced by cancellation are
   V_i=-gamma_i(a+b zeta_i),
   b_i=-gamma_i b+eta_i(a+b zeta_i),
   a_i=V_i-b_i zeta_i.

After these principal parts cancel, the rational expression has no poles in the finite X-plane; it is a polynomial of degree<=1. Its polynomial part at infinity equals the sum of the old parts a_i+b_i X+2 d_i b_i and a+bX from the new term (the latter's extra tail is O(X^(1-m)), strictly negative degree). Thus the remaining polynomial C+S X has coefficients
   C = C_a a + C_b b,
   S = S_a a + S_b b,
where
   C_a = 1-sum gamma_i + sum (2d_i-zeta_i) eta_i,
   C_b = sum [-2d_i gamma_i + (2d_i-zeta_i) eta_i zeta_i],
   S_a = sum eta_i,
   S_b = 1-sum gamma_i + sum eta_i zeta_i.
We prove this two-by-two matrix nonsingular over C(T), by exact formal power series at T=0.

Set x_i=T/r_i, so d_i=zeta_i(1-x_i). Direct substitution gives
   gamma_i = Delta^2/[m^2 (1-x_i)^2],
   eta_i = zeta_i^(-1)/m^2 *
        [2 Delta^2/(1-x_i)^3
         -(2m Delta-(m-1)Delta^2)/(1-x_i)^2].
The bracket equals, modulo T^m, the series
   E(x_i)=2/(1-x_i)^3-(m+1)/(1-x_i)^2
          = sum_(k>=0) e_k x_i^k,
   e_k=(k+1)(k+1-m).
The displayed bracket has coefficients in C[[T^m]] multiplying x_i powers. For all integers k, sum_i r_i^k is m when m|k, otherwise zero. Consequently C_a,S_b contain only T powers divisible by m: in them eta factors zeta_i^(-1) cancels, and gamma_i has no zeta; extra (1-2x_i) does not alter the residue argument. At T=0, sum gamma_i=1/m and sum zeta_i eta_i=(1-m)/m (also sum (2d_i-zeta_i)eta_i same), so constant terms vanish. Thus C_a,S_b=O(T^m).

For S_a=sum eta_i, the factor zeta_i^(-1)=r_i^(-2) forces k congruent m-2 mod m. The smallest allowed nonnegative k is m-2 (<m). Its coefficient is e_(m-2)/m=-(m-1)/m. Therefore
   S_a = -(m-1)/m * T^(m-2) + O(T^(2m-2)).
For C_b, extract zeta_i/m^2 = r_i^2/m^2 from both summands. The remaining expression modulo T^m apart from the x_i dependence is
    -2/(1-x_i) + (1-2x_i) E(x_i).
Hence allowed k are congruent2 mod m; since m>=3, least k is2 (<m). Its coefficient before root averaging is
    -2 + e_2 - 2 e_1
    = -2 + 3(3-m) -4(2-m)=m-1.
Thus
   C_b = (m-1)/m * T^2 + O(T^(m+2)).
Here O(T^j) denotes exact membership in the formal ideal T^j C[[T]], not numerical approximation; Delta corrections begin at degree m and only affect the later allowed residue.

It follows
   det [[C_a,C_b],[S_a,S_b]]
        = ((m-1)/m)^2 T^m + O(T^(2m)),
nonzero as rational function in T. Therefore a=b=0 and all a_i,b_i=0 from their forced equations. This proves independence over C(T), hence the coefficient determinant polynomial of actual alpha,beta is nonzero (one may choose complex T away from its finitely many zeros/poles). This removes the even-cycle diagonal obstruction of the prior root-unity approach. It is not based on any unverified generic product-root code theorem.

## 4. All u actual rank and ordinary root consumer

By §2 or §3, choose nonzero alpha,beta where determinant from §1 is nonzero AND all offdiagonal products distinct. Nonempty opens intersect in irreducible parameter space (C*)^(2n). At these actual physical radial labels K_i direct sum=K, so actual marked conormal after u0 aux is zero. The raw conormal after n ordinary tangents is h*n^2 - n*(h+2*n-2)= h*u0. Every tangent contributes at most h+2n-2 and each aux at most h. Since actual full rank with u0 means that raw sum is exactly ambient, all these radial rows independent modulo ordinary tangent span, and ordinary tangent rows attain their raw count. Thus every prefix u<=u0 gives exact rank n*(h+2*n-2)+h*u; every append u>=u0 remains full. True generic maximum rank agrees, as all are actual nonzero minors and universal upper bound. This also handles h=2,u0=0.

For every integer h>=3, consider ordinary no-aux shape
   A=B=h+1, C=h(h-1), S=A+B+C-2=h(h+1), R=h^2-1.
Sorted A<=B<=C holds at h>=3. N=ABC=R*S; this is perfect. Density ell=AB/S=(h+1)/h has reduced denominator h, unbounded, and floor ell=1. Split the C axis into h-1 width-h vector slabs. Place t=h+1 actual ordinary points in each slab over the two freely variable common core factors A,B. The exact required C-axis aux in each slab are u=R-t=(h+1)(h-2)=u0 from points owned in the other slabs. The actual ordinary tangent decomposition gives, inside each slab, precisely the local rank-full problem in §1; conversely all fibers from other slabs are literal radial terms of the same physical tuple. Each child full-rank open pulls back to a nonempty open in the common supported parameter space because its needed own/other core labels and own slab vectors vary independently in that space. Finite intersection of these opens nonempty. The parent tangent span contains the direct sum of the full slab spaces and hence is full at exactly R. Since perfect N=RS, remove/append ordinary owners for all ordinary ranks, using true generic nonzero minors and the universal raw bound.

For h>=5 the reduced denominator h exceeds previous q<=4 consumers; two other axis densities are integer h-1 but smallest-width binary local 2(h-1)>h+1 and hence prior simple independent-owner gates do not apply. This establishes a new symbolic arbitrary-minimum family for our proof routes, without external novelty claim. The present proof covers the exact projective-frame case t=h+1, M=N=t, and this root family; arbitrary nonzero free strips, larger t/h, and all arbitrary prescribed threefactor dimensions remain outside this proof.

All steps symbolic over characteristic zero, no finite-field tensor seed or duplicate replay. Exact dependencies: ordinary tensor tangent arm definition, elementary Vandermonde and Lagrange interpolation, roots-of-unity power sums, principal parts, formal series, and supported slab actual direct sum. Independent math audit requested including all h odd residual matrix expansions and scope.
