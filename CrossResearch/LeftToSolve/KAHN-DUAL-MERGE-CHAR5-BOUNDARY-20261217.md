# Kahn: local merge obstruction, characteristic-five boundary closure, and the three-coordinate quartic obstruction

2026-12-17 JST. New partial paper results for the actual minimum-order counterexample stratum. No full arbitrary-order proof, Lean verification, or historical priority claim.

## 1. Audit and scope

The audit KAHN-MINIMAL-DEFICIT-AUDIT-DUAL-LOCAL-20261217.md (blob e409baeea3b370406235c8898270113443d0e3cf) is the starting point. If n is the minimum order of a Kahn counterexample over a field, every proper independent subfamily of its row forms has nonzero product in the cube quotient: choose an invertible smaller column minor and set the other coordinates to zero. Therefore the doubled permanent rank is exactly n-1. In particular all minimum-counterexample strata with deficit k>=2 in the earlier D2 strategy are vacuous. The general annihilator formula for arbitrary products remains valid, but those strata must not be counted as new exclusions of minimum counterexamples. The present results use the actual k=1 problem.

Original problem: https://www.openproblemgarden.org/op/the_permanent_conjecture ; M. DeVos, Matrix Choosability, JCTA 90 (2000), 197-209, Conj. 3.3, DOI 10.1006/jcta.1999.3026. Official reduced target: https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2 . The December 14, 2026 characteristic-zero Saxton-Yu proof claim https://itsdavis.com/solved-conjectures/results/saxton-yu/ explicitly makes no claim for positive characteristic and is not externally refereed or Lean-checked. We do not depend on it. A limited literature search did not certify novelty.

We use the previously proved general odd-prime pair criterion in KAHN-GENERAL-PRIME-PAIR-KERNEL-20261217.md (blob b044f3e72b28e796707161b39a0579711e793de0), including its basis-independent version when the union of supports has size >=p. We use Wilson's inclusion-rank theorem (R. M. Wilson, European J. Combin. 11 (1990), 609-615, DOI 10.1016/S0195-6698(13)80046-7) for multiplication by a full-support linear form below its middle degree. No dependence on the claimed order-seven paper chain, which was not independently reaudited here.

Notation: F is an algebraically closed field of characteristic p>=5 unless explicitly indicated otherwise; R_n=F[x_1,...,x_n]/(x_j^3). Algebraic closure is legitimate for studying a global counterexample: nonzero determinant and coefficientwise vanishing persist, then choose minimum order over that closure. Let L,M_1,...,M_(n-1) be a basis of the degree-one space, Q=prod M_i, and assume LQ=0 in R_n, Q!=0. In a minimum-order counterexample Q!=0 follows from the audit. The vector v dual to L satisfies L(v)=1 and M_i(v)=0. Write T=supp(v), t=|T|, local variables X on T, outside variables Y on its complement, q=n-t. Scale the local variables to make v have entries 1 on T and zero elsewhere. Write L=A(X)+C(Y) with A(1,...,1)=1, and s=|supp C|. Rescale the s active outside variables so C is the sum of those variables. Each companion M_i has local part in W={linear forms on X vanishing at (1,...,1)}. The outside restrictions of the M_i span the whole q-dimensional outside linear space, because their full span equals v^perp, which contains every outside coordinate form. All computations are in the graded cube ring, using ordinary polynomial representatives only where explicitly indicated.

## 2. Leading local degree and boundary reconstruction

Write Q=sum_d Q_d by local degree, and let d0 be the least d with Q_d!=0.

Lemma 1. In every characteristic different from 2,3, d0>=3. For a minimum-order counterexample d0<=2(t-1).

Proof. Let T_d be the image in (R_T)_d of ordinary homogeneous degree-d polynomials in W. Each Q_d belongs to T_d tensor (R_out)_(n-1-d). The local-degree-(d+1) equation is A Q_d+C Q_(d+1)=0; thus, coefficientwise on the outside monomial basis, every local coefficient g of Q_d satisfies A g in T_(d+1).

For d<=2 choose ordinary representatives g0 in Sym^d(W), h in Sym^(d+1)(W) of g and A g. The polynomial G=A g0-h belongs to the ordinary local cube ideal. With D=sum partial/partial x_i on local variables, D G=g0 and D^2 G=0 since D A=1 and D annihilates W. For d<=1 the degree of G is <3, so G=0. For d=2, G=sum c_i x_i^3, and D^2 G=6 sum c_i x_i forces G=0. In every case g=0. This proves the lower bound. The derivative is on ordinary polynomials, not on the cube quotient.

For the upper bound choose any local coordinate x_i. Setting x_i=0 is injective on the span of the M_i, since its one-dimensional kernel F x_i does not meet v^perp (v_i=1). By smaller-order minimality the restricted product is nonzero. All its local degrees are at most 2(t-1) by capacity; hence d0<=2(t-1). QED.

Lemma 2. Assume s>=p and d0>=n-p. Then necessarily d0=n-p and
    Q=L^(p-1) g(X),    g in (R_T)_(n-p), g!=0.                (1)

Proof. For multiplication by C on the outside degree b<=p-1 the kernel is zero if b<p-1, and is the single line F C^(p-1) if b=p-1. To recall the argument, restrict first to the active s variables. Embed their cube algebra into the Boolean square-zero algebra on 2s variables via y_i -> a_i+b_i. The images of bounded monomials are independent since 2 is invertible. Multiplication by the sum is the subset-inclusion matrix whose Wilson diagonal factors on degree b<s are b+1-i, i=0,...,b, with multiplicities binom(2s,i)-binom(2s,i-1). For b<p-1 all are nonzero; at b=p-1 only i=0 drops, of multiplicity one. Since C^p=0 and C^(p-1)!=0 (a squarefree coefficient suffices), this gives exactly the stated kernel in the cube subspace. Outside inactive variables are handled by comparing their monomials; positive inactive degree strictly lowers the active degree and yields no additional kernel.

The lowest-degree equation gives C Q_d0=0. Its outside degree is n-1-d0<=p-1, hence d0=n-p and Q_d0=C^(p-1)g for a nonzero local g. For j=1,...,p-1, the equation C Q_(d0+j)=-A Q_(d0+j-1) determines Q_(d0+j) uniquely because the outside degree p-1-j has injective multiplication by C. The solution is (-1)^j C^(p-1-j) A^j g. If a local degree exceeds capacity, this expression is simply zero. Sum over j, using binom(p-1,j)=(-1)^j mod p. No remaining higher degree can have nonnegative outside degree. This proves (1).

## 3. A general merge obstruction at the boundary

Assume the hypotheses of Lemma 2, so Q=L^(p-1)g. For each companion M write M_out for its outside part. Multiplication by M^(p-1) annihilates Q, because M divides Q and M^p=0 by Frobenius. Comparing the lowest local degree d0 gives
    g tensor C^(p-1) M_out^(p-1)=0.
Thus C^(p-1) M_out^(p-1)=0. The previous odd-prime pair criterion applies because C has support >=p. If M_out is proportional to C take its residual zero; otherwise some nonzero member of their span has support <=(p-3)/2. This member cannot be a multiple of C, so rescale it. We obtain
    M_(i,out)=a_i C+u_i,   |supp(u_i)|<=(p-3)/2.              (2)
This holds even if some outside coordinates are inactive for C.

Theorem A (merge test). Let S be a subset of the active outside coordinates such that
    2<=|S|<=s-(p-1)/2.
For every nonzero weight vector (w_j:j in S) with sum_j w_j=0, at least three companion rows must satisfy
    sum_(j in S) (u_i)_j w_j !=0.                            (3)

Proof. Use the valid cube-algebra homomorphism y_j -> w_j z for j in S, leaving every other coordinate unchanged (the target includes the new variable z, with z^3=0). The image C' of C contains no z because the weights sum to zero; it is the sum of s-|S| other active variables. C'^(p-1)!=0: there are enough remaining coordinate capacities, and (p-1)! divided by products of factorials 0!,1!,2! is nonzero. Formula (1) now shows that the image Q' is independent of z and nonzero, the latter by its lowest local-degree term C'^(p-1)g, a nonzero tensor product in disjoint sets of variables.

The number of rows with nonzero z coefficient equals the number in (3). It is at least one: otherwise all outside restrictions would annihilate the nonzero vector supported on S, contradicting their full rank q. If this number is a=1 or 2, the coefficient of z^a in the image product of the M_i is the product of the a nonzero z coefficients times the product F0 of the other factors (independent of z). Since Q' is independent of z and a<=2, this coefficient must vanish. Hence F0=0, which annihilates the entire image product Q', contradiction. This proves (3), without any cancellation in the cube ring.

Corollary A1. Under the same conditions on S, the number of residuals u_i whose support meets S is at least |S|+1.

Indeed if this number is at most |S|, impose the sum-zero equation and the vanishing of at most |S|-2 of the corresponding row evaluations, enough to leave at most two responding rows. There are at most |S|-1 homogeneous linear equations on |S| variables, so a nonzero solution exists over F. This contradicts Theorem A. This is a support expansion condition on residuals in an actual k=1 boundary, in arbitrary p and n. It does not by itself exclude p>=7.

## 4. Characteristic five closure in the boundary range t<=4

Theorem B. In characteristic 5, under the assumptions s>=5 and t<=4, a vanishing product LQ=0 with Q!=0 cannot have d0>=n-5.

Proof. If it did, Lemma 2 and (2) would hold with p=5. Every u_i is either zero or a nonzero multiple of a single outside coordinate. Let m_j count the nonzero residuals on coordinate j. Since the M_(i,out) span q dimensions and belong to the span of C and the represented coordinate forms, at least q-1 outside coordinates are represented. Every inactive outside coordinate is represented, since its C coefficient is zero and otherwise every M_(i,out) would have zero there. Thus at most one active coordinate has m_j=0. The total number of residual rows is at most n-1=q+t-1; the q-s inactive coordinates require at least one each, so
    sum_(j active) m_j <= s+t-1 <= s+3.

There exist two distinct active indices a,b with 1<=m_a+m_b<=2:
- If one active coordinate a is missing, the other s-1 counts are positive, and at least one is <=2 because 3(s-1)>s+3 for s>=5.
- Otherwise all s counts are positive. If at most one were 1, the sum would be >=2s-1>s+3, contradiction. Thus two counts equal 1.

Take S={a,b} and weights (1,-1). Exactly m_a+m_b rows respond, hence one or two, contradicting Theorem A (the required capacity holds since s-2>=3>=2). QED.

Important actual minimum-order consequence: p=5, n=8, t=3 and s=5 are impossible. Indeed Lemma 1 gives d0>=3=n-5, so Theorem B applies. This closes exactly the p=5, n=8, dual-support-three, full-outside-support boundary left open in Section 5 of KAHN-MINIMAL-DEFICIT-AUDIT-DUAL-LOCAL-20261217.md. It does not prove all order-eight cases: t>=4, or t=3 with s<5, and other positive-characteristic branches remain to analyze. More generally the same exclusion holds for p=5, n=9, t=4, s=5 IF the local degree-three term of Q vanishes, and for p=5, n=9, t=3, s>=5 if d0>=4. These extra conditions are essential.

## 5. Independent obstruction: support-three dual and a rank-one leading quartic

Theorem C. In a minimum-order counterexample in any characteristic !=2,3 over an algebraically closed field, suppose the dual support t=3. If d0=4, the outside-coefficient span of Q_4 has dimension at least two. Equivalently Q_4 cannot be a nonzero simple tensor g(X) H(Y).

Proof. Lemma 1 already shows d0 is either 3 or 4. Suppose d0=4 and Q_4=g tensor H with g,H!=0. By taking a nonzero outside coefficient, g lies in T_4, the image of the ordinary degree-four polynomials in the local difference space W. Denote the three variables x,y,z; write the six bounded quartic coefficients of g as
    a=[y^2z^2], b=[xyz^2], c=[xy^2z],
    d=[x^2z^2], e=[x^2yz], f=[x^2y^2].
For an ordinary representative g0 in Sym^4(W), Dg0=0 where D=partial_x+partial_y+partial_z. The coefficient of xyz in this derivative is 2(b+c+e). Terms in the cube ideal cannot contribute to xyz after one derivative, so
    b+c+e=0.                                               (4)

Setting any one of x,y,z to zero preserves independence of the companions, as in Lemma 1. All local degrees >4 vanish in the two-variable target. Therefore the restricted product is nonzero precisely when the image of g is nonzero, and this gives a,d,f all nonzero.

For every scalar lambda!=1, merging z -> lambda y is also injective on the companion linear space: its kernel on linear forms is F(z-lambda y), whose evaluation at the normalized dual vector is 1-lambda!=0. The target has n-1 variables, so the smaller-order nonvanishing applies. Local degrees >4 again vanish. In local degree 4 the sole bounded monomial is x^2 y^2, with coefficient f+e lambda+d lambda^2. Thus this quadratic has no root other than 1. Since its constant and leading coefficients are nonzero and the field is algebraically closed, it equals f(lambda-1)^2, giving d=f and e=-2f. Merging z -> lambda x likewise yields f+c lambda+a lambda^2, and merging y -> lambda x yields d+b lambda+a lambda^2. Both must be nonzero for every lambda!=1, hence a=d=f and b=c=e=-2f. This contradicts (4) because -6f!=0. QED.

Corollary C1. In characteristic p>=5, n=p+4, dual support t=3 and outside support s>=p, the local degree-three part Q_3 is necessarily nonzero. Otherwise d0=4 by Lemma 1, and the lowest outside-degree p-1 multiplication kernel is one-dimensional by Lemma 2, forcing Q_4 to be a simple tensor, contrary to Theorem C. Equivalently the next boundary must be studied in local degree three, not four. Theorem C also applies whenever the dimension-one leading-coefficient condition is obtained by another means.

## 6. Executed regressions and remaining work

Actually executed check_kahn_dual_merge.py using Python 3 standard library in the local container. It independently checks the residual multiplicity argument for q=5,...,10, 5<=s<=q, 1<=t<=4; constructs the exact integer matrix of local quartic coefficients in the two difference variables and verifies its rank over F5,F7,F11,F13 and the quadratic merge constraints; and checks Wilson's diagonal nullity counts in the stated small-prime ranges. The Wilson checks are integer-index calculations, not a second direct matrix-rank proof.

Actual stdout:
    singleton/missing-group capacity patterns 96993 PASS
    normalized local quartics in the invariant hyperplane 38600 PASS
    Wilson diagonal nullity cases 24 PASS

Total 135617 supplementary checks. The field-general arguments above, not finite tests, establish the results. The code and actual log are saved separately.
SHA256:
    f4f83db402d72c37425513c142a961243e1f6c9c794c513d18401a1847b16098  check_kahn_dual_merge.py
    6900643b424e54ab65a30b13f324e77219fdfac29f9f209770c615a251eb6a1a  check_kahn_dual_merge.log

Remaining targets: (i) p=5,n=8,t=3 with incomplete outside support s<5, (ii) t>=4 and the remaining actual minimum-order branches, (iii) p>=7 at the reconstructed boundary with larger residual supports, using the general merge criterion, (iv) the mixed-degree and high-order local quotient kernels not covered by this note. The unrestricted conjecture and historical priority remain unresolved. No Lean execution, official submission, or full independent recertification of previous fixed-order proofs.
