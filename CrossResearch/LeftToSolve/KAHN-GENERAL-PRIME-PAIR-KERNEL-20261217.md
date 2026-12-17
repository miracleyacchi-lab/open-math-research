# Kahn permanent conjecture: general odd-prime pair obstruction and power-kernel formula
2026-12-17 JST. New general partial paper results relative to this repository. Not an arbitrary-order proof of Kahn, not Lean-checked, and no claim of historical priority.

## 1. Scope and existing research

Let F be a field, R_m=F[x_1,...,x_m]/(x_1^3,...,x_m^3), with its ordinary grading; negative homogeneous degrees mean the zero space. The Kahn conjecture for char !=2 is equivalent to nonvanishing of the product of n independent linear forms in R_n: if e_i in {0,1,2} sum to n, the coefficient of x^e in the row product multiplied by prod_i e_i! is the permanent of the corresponding multiset of columns from [A A]. Char 2 follows from determinant=permanent; char 3 also follows from invariance of the cube ideal under linear changes by Frobenius.

The existing six-form all-field paper proof is KAHN6-ALL-FIELDS-20261217.md (previously read), and KAHN7-DENSE-CHAR7-20261217.md proves the dense-row characteristic-seven case on paper. KAHN5-20261217.md gives pair classification for p=5, m=5 and Wilson inclusion-matrix kernels in degrees p-1,p. The present two theorems extend these tools to all odd primes and the stated unrestricted degrees/ambient dimensions, rather than adding another individual prime computation.

Official H2: https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2 (column support zero or >=4, arbitrary algebraically closed field, arbitrary independent forms). It is still open. The public parent reduction is checked; this note does not close H2. See original problem https://www.openproblemgarden.org/op/the_permanent_conjecture ; Yu, The Permanent Rank of a Matrix (Part Two), 2026, https://doi.org/10.20944/preprints202603.0035 ; Kirkup, Trans. AMS 360 (2008), 3591–3619, Proposition 20 (char 3); and the claimed characteristic-zero Saxton–Yu result, 2026-12-14, https://itsdavis.com/solved-conjectures/results/saxton-yu/audit/ (not externally refereed or Lean-checked). A bounded web search did not locate the precise pair theorem below for all odd p; this is not a priority certification.

## 2. Theorem A: exact pair criterion, all odd primes, all m >= p

Let char F=p be an odd prime and m>=p. Put L=sum_i x_i, M=sum_i a_i x_i. Then in R_m,

    L^(p-1) M^(p-1)=0
    iff min_{a in F} |supp(M-aL)| <= (p-3)/2.

This includes proportional M. Equivalently, writing h for the largest multiplicity among the ratios a_i, vanishing occurs iff m-h <= (p-3)/2.

### Easy direction

Every linear form T has T^p=0 in R_m by Frobenius. In particular L^(p-1)(M-aL)^(p-1)=L^(p-1)M^(p-1), since all other terms contain L^p. If M-aL is supported on at most (p-3)/2 variables, its degree-(p-1) power exceeds the total exponent capacity of those variables and vanishes.

### Reverse direction, m=p

Suppose all ratio multiplicities are <=(p+1)/2. Let the distinct values be b_1,...,b_r with multiplicities m_1,...,m_r, sum m_i=p. Use binary indeterminates X,Y, l_i=X+b_i Y and

    G=prod_i l_i^(2m_i),
    H=prod_i l_i^(2m_i-2),
    D=prod_i l_i.

For e_j in {0,1,2}, sum e_j=2p-2, the coefficient of x^e in L^(p-1)M^(p-1) is the nonzero scalar ((p-1)!)^2/prod e_j! times [X^(p-1)Y^(p-1)] prod_j (X+a_jY)^e_j. This follows by the multinomial expansion; factorials are invertible. The exponent deficits 2-e_j sum to two. Each ratio has at least two labelled copies in G, hence removing any two factors l_i,l_j (including i=j) is realized by some bounded e. Thus supposed vanishing means the central-coefficient functional is zero on every G/(l_i l_j).

Claim: the binary homogeneous forms D^2/(l_i l_j), i<=j, span the full space of degree 2r-2. To see this, dehomogenize at Y=1. The r polynomials D^2/l_i^2 isolate the r distinct roots -b_i under evaluation; their residues are independent modulo D. The other r-1 polynomials D^2/(l_1 l_j), j=2,...,r, are D times degree r-2 polynomials D/(l_1 l_j). Evaluation at -b_2,...,-b_r makes the latter polynomials independent, so they span the degree <=r-2 polynomials. Consequently these 2r-1 elements form a basis of the degree <=2r-2 polynomials. Homogenization proves the claim (r=1 is also immediate).

Therefore the central coefficient of H times every homogeneous form of degree 2r-2 vanishes. Taking monomial multipliers shows that all coefficients of H in which both X- and Y-exponents are <=p-1 vanish. More explicitly, H has degree h0=2p-2r and a monomial X^i Y^(h0-i) contributes to the central coefficient with the multiplier X^(p-1-i)Y^(p-1-h0+i) exactly when both multiplier exponents are nonnegative. Hence

    H in (X^p,Y^p).

If h0<p, this contradicts H!=0. Otherwise put q=h0-p=p-2r>=0; dehomogenizing the membership gives

    f(t)=H(t,1)=t^p U(t)+V(t), deg U,deg V <=q <p.

The polynomial f is monic of degree h0. All its positive root multiplicities 2m_i-2 are <=p-1 by the assumed multiplicity bound. In particular none is divisible by p. Let r'<=r count its distinct roots of positive multiplicity. Then gcd(f,f') has degree h0-r'. Since (t^p)'=0, this gcd divides

    W=U f'-U' f=U V'-U' V.

If W!=0, its degree is at most 2q (indeed at most 2q-1), whereas

    h0-r' >= 2p-3r > 2p-4r = 2q,

a contradiction. Thus W=0. U!=0 by the degree of f. If V=0, the root 0 has multiplicity >=p. Otherwise cancel gcd(U,V) to obtain coprime U0,V0 with U0 V0'-U0' V0=0. Coprimality implies U0 divides U0' and V0 divides V0'; each derivative is zero by the degree inequality. Since their degrees are <p, both are constant. Thus V=cU and f=U(t)(t^p+c). Over an algebraic closure the last factor is a p-th power of a linear form. This contradicts the root-multiplicity bound. (All roots of f already lie in F.) This proves the reverse direction for m=p.

### Arbitrary m>=p

Assume m-max_i m_i >=(p-1)/2. With k=(p+1)/2, sum_i min(m_i,k)>=p: if two multiplicities exceed k, their capped sum exceeds p; if exactly one exceeds k, the capped sum is k plus its complement, at least p; otherwise it equals m. Select p coordinates with no ratio repeated more than k times. Setting all other coordinates to zero is a valid algebra homomorphism, and the case m=p gives a nonzero image. This proves A.

### Basis-independent version

For any two independent forms U,V whose union of supports has size m>=p, U^(p-1)V^(p-1)=0 iff some nonzero form in span(U,V) has support <=(p-3)/2. In fact elementary GL2 changes of basis preserve the product up to nonzero scalar, by the same Frobenius binomial calculation. After extending to an algebraic closure choose a combination nonzero on every active coordinate (avoid finitely many projective directions) and rescale the variables. Apply A. The small-support direction descends to F: since its support is smaller than m, it kills at least one active coordinate, whose nonzero linear functional on F^2 has a one-dimensional F-defined kernel. The direction and support are consequently defined over F. No finite-field sampling is needed.

## 3. Theorem B: exact kernel of a power of a linear form below the middle degree

Let char F=p be odd, L a linear form with support s, 1<=k<p, d>=0, and 2d+k<=2s. Then

    ker(L^k : (R_m)_d -> (R_m)_(d+k))
       = L^(p-k) (R_m)_(d-p+k).

In particular for k=1 and d<s this describes every kernel, not only d=p-1,p. If d<p-k the right hand side is zero. In characteristic zero, multiplication by L^k is injective under the same degree inequality for any k>=1.

Proof: rescale support variables to make L the sum. First work with exactly s variables. Embed R_s in the Boolean algebra
B=F[z_1,w_1,...,z_s,w_s]/(z_i^2,w_i^2) by x_i -> z_i+w_i. This is injective since the images of bounded monomials have disjoint multidegree patterns and x_i^2 maps to 2 z_i w_i. Its image is precisely the fixed subalgebra under the independent swaps of z_i,w_i, because the orbit sums of Boolean monomials are the images of the bounded monomials up to nonzero scalars. Write H for the sum of the 2s Boolean variables.

For t<=v and t<=N-v, Wilson's incidence rank theorem (R.M. Wilson, European J. Combin. 11 (1990), 609-615, Theorems 1 and 2, https://www.sciencedirect.com/science/article/pii/S0195669813800467/pdf#page=1) gives rank modulo p of the inclusion matrix from t-subsets to v-subsets of an N-set: sum of C(N,i)-C(N,i-1) over 0<=i<=t with binom(v-i,t-i) nonzero mod p. H^k is k! times this matrix (transposed as needed), with N=2s,t=d,v=d+k. The assumption ensures applicability.

Write r_i=(d-i) mod p, 0<=r_i<p. By Lucas's theorem, binom(d+k-i,k) vanishes mod p iff r_i>=p-k. Hence the nullity of H^k is the sum of C(N,i)-C(N,i-1) over precisely these i. For d>=p-k, apply Wilson again to H^(p-k): B_(d-p+k)->B_d. The nonzero diagonal contributions are exactly the same indices: binom(d-i,p-k) is nonzero iff r_i>=p-k, and this entails i<=d-p+k. The Wilson inequality for the second map follows from the first. If d<p-k the index set is empty. Thus rank of the second map equals nullity of the first. Their composite is zero by H^p=0. Equal dimensions give equality of kernel and image.

For any fixed-vector element in this kernel, average a preimage under H^(p-k) over the 2^s coordinate swaps; the group order is invertible since p is odd. The averaged preimage is fixed and gives the same element. Transport to R_s to obtain the equality there. Extra variables outside support are handled by decomposition into their fixed bounded monomials. Each inside degree d-j obeys the same inequality, and the image preimages combine in total degree d-p+k. In characteristic zero the inclusion matrix has full column rank in the same range by Wilson's diagonal form; averaging is unnecessary for injectivity. QED.

## 4. Consequences for Kahn, and unresolved part

For n independent forms with one form L supported on at least n variables, suppose their product LQ vanishes, where Q is the product of the other n-1 forms. Theorem B gives

    Q=L^(p-1) N, N in (R_m)_(n-p), if p<=n;
    Q=0 if p>n or characteristic zero.

The latter contradicts the (n-1)-form theorem whenever that theorem is already established. For arbitrary n>=p the first equality replaces the dense-row annihilator question by a lower-degree multiplier; this equality does not assert N is uniquely determined.

In particular take n=p, suppose the complementary product is nonzero (e.g. by the previous-order theorem). Then Q=c L^(p-1), c!=0. For each other form M_i, multiplication by M_i^(p-1) shows L^(p-1)M_i^(p-1)=0. Theorem A in its basis-independent form yields

    M_i=a_i L+u_i,  1<=|supp(u_i)|<=(p-3)/2.

Indeed the short-support direction in span(L,M_i) is not L, because L has at least p nonzero coordinates. Nonzero u_i follows by independence. Also a_i!=0: otherwise restricting all variables in supp(M_i) to zero would annihilate Q but leave L^(p-1) nonzero (at least p-(p-3)/2 active variables, enough capacity and nonzero multinomial coefficients). The u_i are independent modulo L. This is an exact all-prime sparse residual reduction conditional on Q!=0, extending the p=5,7 mechanisms. For p=3 it immediately excludes any independent companion; characteristic 3 is already known. For p>=11 the residual supports have size greater than two, so the previous small graph certificate is not sufficient.

Still unresolved: n=7 characteristic 5, the no-dense-row cases of n=7 for other odd positive characteristics, and general n. In particular, when n>p the identities L^(p-1)M_i^(p-1)N=0 do NOT imply L^(p-1)M_i^(p-1)=0; cancellation in this ring with zero divisors is invalid. No claim of complete proof. No changes to earlier files or official LTS submissions. No Lean kernel check.

## 5. Exact finite regression (independent of paper proof)

Ran Python exact modular polynomial division for every ratio multiset over F_p of size p for p=3,5,7, and 250 seeded multisets each for p=11,13,17,19,31. Every test agrees with Theorem A. Also checked multiplicity partitions for the extension to m>=p and direct cube monomial multiplication matrices for Theorem B. These are regressions, not a proof across all fields.

Results:
    exhaustive ratio multisets 3 10 PASS
    exhaustive ratio multisets 5 126 PASS
    exhaustive ratio multisets 7 1716 PASS
    seeded ratio multisets 11 250 PASS
    seeded ratio multisets 13 250 PASS
    seeded ratio multisets 17 250 PASS
    seeded ratio multisets 19 250 PASS
    seeded ratio multisets 31 250 PASS
    extension multiplicity partitions 3 135 PASS
    extension multiplicity partitions 5 260 PASS
    extension multiplicity partitions 7 478 PASS
    extension multiplicity partitions 11 1458 PASS
    extension multiplicity partitions 13 2442 PASS
    cube-algebra exact kernel identity 3 42 PASS
    cube-algebra exact kernel identity 5 72 PASS
    cube-algebra exact kernel identity 7 92 PASS
    cube-algebra exact kernel identity 11 110 PASS

Replay code stored alongside this note if the separate upload succeeds. Theorem A proof uses only elementary polynomials and Frobenius; Theorem B uses the cited published rank theorem and Lucas. Next prioritize multipliers N of degree two for n=7,p=5 and sparse residual projections; do not replace the arbitrary-field proof by prime-field enumeration.
