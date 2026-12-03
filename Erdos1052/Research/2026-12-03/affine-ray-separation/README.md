# Erdős 1052 — separation of affine errors across several unary extensions

2026-12-03 JST. **M: paper proof using Schlickewei's p-adic Subspace Theorem. C: executed arithmetic controls. P: uncompiled Lean arithmetic candidates. O: the absolute upper bound in original H2 remains open.** This report proves finiteness in a new structural class of finite exact solutions, allowing unbounded lengths and unbounded local/global charges. In particular it treats several simultaneously growing rays with a common multiplier product and the same, or sufficiently close, accumulated affine errors. It does not assume all divergent solutions have this structure.

Workflow: no GitHub API, git fetch/push, PR or remote ledger operation was attempted, following the latest research instructions. Last known exact H2 blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and pinned parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 remain the target. Local rootward_cut, forced_leaf_interval, reverse_ray, selected_vertex_cap, matched_transfer and unconditional_audit reports were consulted; the nine SHA256SUMS entries of forced_leaf_interval verified. The prior results are inputs, not new counts. Current remote/concurrent novelty not checked. No claim of literature-wide priority.

## 1. Exact source setup

For a positive exact balance, distinct ordinary primes P exclude 2,5 and

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_(p in P)p.

Unique supply at each ordinary prime gives two disjoint complete finite forests D2,D5. A vertex satisfies p+1=2^h 5^t prod(children). With w=v5(2^a+1), the exact identities are

    2^a+1 = 5^w prod(binary source roots),
    5^e+1 = 2 prod(five source roots),
    a = sum_P h,
    e = w+sum_P t.

Fix a finite seed forest, its allocation to the two sources, a fixed w, and designated distinct seed roots c_i>=3 for i=1,...,k. Exactly r designated roots are binary, s are five-side, k=r+s>=1. Consider a family of exact solutions obtained by appending to each designated root a finite unary chain (possibly empty). Every added vertex has exactly the preceding path vertex as its ordinary child; there are no other added vertices, merges, or modifications. The last vertex in each chain (or its unchanged seed root) is an actual source root. Other roots and seed vertices remain fixed. This is a restrictive structural assumption on the *finite* solutions, not merely on their pointwise limits.

For path i let H_i,T_i be the sums of appended h,t, and B_i=2^H_i 5^T_i. The endpoints p_i have the exact representation

    p_i = c_i B_i - A_i,
    0 <= A_i < B_i,
    A_i/B_i = sum_(j=1)^length 1/(M_1 ... M_j), M_j=2^h_j 5^t_j>=2.

Proof: B,A initially 1,0; appending M replaces (B,A) by (MB,MA+1). Since B-A>=1 and M>=2, MA+1<MB. This is true for composite integer models too. All actual solutions also have ordinary prime labels and unique supply.

Assume the total valuations on the paths have common variable parts with fixed offsets:

    H_i=H+alpha_i, T_i=T+beta_i,

where H,T>=0 and alpha_i,beta_i>=0 are fixed integers. A uniformly bounded spread of H_i and T_i suffices for this form after passing to a subsequence, by subtracting the minima and fixing the offsets. Put U=2^H,V=5^T,d_i=2^alpha_i 5^beta_i, M=lcm_i(d_i), B=MUV, lambda_i=d_i/M. Then the scaled integer errors E_i=A_i*M/d_i lie in [0,B), and

    p_i=lambda_i(c_i B-E_i).

Set E=min_i E_i, delta_i=E_i-E, Delta=max_i delta_i. In particular all delta_i are nonnegative integers, at least one equals zero, and Delta<B. This definition compares the normalized errors A_i/B_i on a common denominator; it does NOT assume the intermediate multipliers are identical or synchronized in time. The same multiplier word is the special case of common d_i=1 and Delta=0. Other offsets may be fixed without requiring a fixed alphabet of multipliers.

The two source equations are exactly

    C2 prod_(i in binary)(c_i MUV-E-delta_i) = A U^k+1,       (1)
    C5 prod_(i in five)(c_i MUV-E-delta_i) = D V^k+1.         (2)

Here C2=5^w R2other prod_binary(lambda_i)>0, C5=2 R5other prod_five(lambda_i)>0 are fixed positive rationals. A=2^a0,D=5^e0 are fixed positive integers, where a0=sum_seed h+sum alpha_i and e0=w+sum_seed t+sum beta_i. Therefore a=a0+kH,e=e0+kT. No approximation or relaxation is used in (1)-(2). In H2 the prior source-valuation cap on w permits a constant-w subsequence; this report can simply fix w without using that cap.

## 2. Small variable coefficients at distinct 2,5 monomials (M)

Lemma. Fix a finite set I of distinct pairs (i,j) of nonnegative integers, m=|I|>=2, C>0 and 0<=gamma<1/(m+1). Put Z=min(U,V). There exists a threshold Z0 (not asserted effective here) such that no identity

    sum_((i,j) in I) a_ij U^i V^j =0,
    U=2^H, V=5^T, H,T>=0,
    0<max |a_ij|<=C Z^gamma, a_ij integers

holds for Z>=Z0. The coefficients may vary with H,T; zero coefficients are allowed. Distinct monomials and nontrivial coefficient vector are essential.

Proof. Suppose there are such identities along Z->infinity. Pass to a subsequence with a fixed nonzero support. Let y_i be the terms, each nonzero. Among all nonempty subsets for which a fixed nontrivial rational linear relation holds on some infinite subsequence, choose one of minimum cardinality n and such a subsequence; use integer relation coefficients, absorbing them into the original coefficients. Discard coefficient-zero indices. We obtain w_1+...+w_n=0 with w_i=b_i U^alpha_i V^beta_i, each b_i nonzero, |b_i|<=A1=C1 Z^gamma for a fixed C1. By minimality n>=2 and there is no fixed rational relation on a smaller subset on any infinite further subsequence. If n=2, equality of the two terms would imply, comparing their 2-adic valuations if alpha_1!=alpha_2 or their 5-adic valuations otherwise, Z<=A1. This contradicts gamma<1.

For n>=3 normalize by g=gcd(|w_i|) and write z_i=w_i/g. The vector x=(z_1,...,z_(n-1)) is primitive because z_n=-sum_(i<n)z_i. Let L=max_i |z_i|. For any two different monomials, one of the 2,5 valuations of their ratio has magnitude at least log_p(Z/A1): the exponent difference in that coordinate is a nonzero integer and the coefficient valuations can differ by at most log_p A1. Consequently L>=Z/A1. For v in {infinity,2,5}, choose one term z_(j_v) of maximum v-adic absolute value and omit it; the other n-1 terms are independent rational linear forms in x. For each place their independence follows from the coordinate forms and z_n=-sum x_i; deleting any one form leaves a matrix of determinant +/-1. There are finitely many possible omission choices, so take a constant choice on a subsequence. At each finite place max |z_i|_v=1 by primitivity. If strip(n) is the positive absolute integer with its factors 2 and 5 removed, then exactly

    prod_(v in {infinity,2,5}) prod_(i != j_v) |z_i|_v
      = prod_i strip(z_i)/L
      <= A1^n/L.

The last inequality holds because dividing w_i by an integer gcd cannot increase its 2,5-free part, and strip(w_i)=strip(b_i). Using L>=Z/A1 and A1<=C1 Z^gamma yields A1^n/L=O(L^(n gamma/(1-gamma)-1)). The exponent is negative since n<=m and gamma<1/(m+1). Thus the product is <=||x||^(-epsilon) for some epsilon>0 and all sufficiently large points (the infinity norm is <=L; norms differ by fixed constants).

Apply Schlickewei's p-adic Subspace Theorem, in n-1>=2 variables, with these independent forms, primitive integer vectors, and the fixed places infinity,2,5. The points lie in finitely many proper Q-linear subspaces. On an infinite subsequence one such subspace supplies a fixed rational linear relation among z_1,...,z_(n-1). Multiplying back by g and the fixed original coefficients gives a relation among fewer of the original y_i, contradicting minimality. This proves the lemma. It explicitly handles vanishing proper subsums, without an unjustified global nondegeneracy assumption. The height L goes to infinity, so repetitions of a fixed primitive vector do not evade the argument.

External theorem: J.-H. Evertse, *The p-adic Subspace Theorem* (May 2011), Theorem 1.1, take its number of forms equal to its dimension, https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf (page 1 inspected). Primary Schlickewei reference: *On linear forms with algebraic coefficients and diophantine equations*, J. Number Theory 9 (1977), 381–392, DOI 10.1016/0022-314X(77)90073-7. This theorem is used as published mathematics, not an assumed conjecture or a kernel-verified Lean declaration. No effective numerical threshold is asserted from this proof.

## 3. Both sources active: polynomial-scale separation (M)

Assume r,s>=1. Let f(E),g(E) be the differences of the two sides of (1),(2), regarded as polynomials in E, of degrees r,s. Their leading coefficients C2*(-1)^r,C5*(-1)^s are fixed and nonzero. After multiplying by fixed denominators, take the ordered Sylvester resultant in E:

    P(U,V,delta)=Res_E(f,g).

An actual common root E implies P=0. View P for fixed delta as a polynomial in U,V with integer coefficients. It is NOT the zero polynomial for any delta. Indeed at U=0, the first polynomial becomes C2 prod_binary(-E-delta_i)-1, independent of V with degree r and nonzero leading coefficient; the second becomes C5 prod_five(-E-delta_i)-D V^k-1. The resultant at U=0, viewed in V, has degree kr and nonzero leading coefficient: for the unscaled f,g it is (C2*(-1)^r)^s*(-D)^r by the root product formula, including repeated roots with multiplicity. Fixed denominator clearing only multiplies by a nonzero constant. Hence the coefficient of V^(kr) on the U=0 line never vanishes, irrespective of the moving delta values.

In the Sylvester determinant of size k, every entry has individual degree in U,V at most k and total degree in delta at most k. Consequently the resultant has individual degree in U,V <=k^2, total degree in delta <=k^2, and at most m=(k^2+1)^2 possible distinct U,V monomials. Its integer coefficients satisfy |a_ij(delta)|<=C3(1+Delta)^(k^2) for a constant C3 depending only on the seed, offsets and cleared denominators. This follows by expanding finitely many fixed polynomials in delta; no assumption of bounded coefficients independent of Delta is made.

Choose

    eta_k = 1/[2 k^2 ((k^2+1)^2+1)].

If Delta<=Z^eta_k, Z=min(U,V), then all resultant coefficients have bound C4 Z^gamma with gamma=1/[2(m+1)]<1/(m+1), so Section 2 forbids P=0 for Z large. Thus for any family with the fixed seed and offsets and a tending to infinity,

    Delta > min(2^H,5^T)^eta_k                                 (3)

for all sufficiently large a. To justify Z->infinity: a->infinity implies H->infinity. Since a five-source designated endpoint satisfies p_i>(c_i-1)B_i and divides 5^e+1, e must tend to infinity, hence T->infinity. Likewise e->infinity implies a->infinity because r>=1. The argument requires both sources active; it is not applied at bounded e.

In particular every such class with fixed bounded Delta (including Delta=0) has uniform finite bounds on both a,e. The exact equations also give U^k comparable to B^r and V^k comparable to B^s with positive fixed constants, because all c_i-E_i/B lie in [c_i-1,c_i]. Thus (3) is a positive power of B as well, with exponent eta_k*min(r,s)/k up to fixed constants. A statement of existence of an exponent bound in this class is rigorous; a computable numerical bound via this particular Subspace Theorem proof has NOT been supplied.

For r=s=1 one can avoid the resultant and improve the exponent. In the simple M=1 case put c,d for the two starts. Subtract the two linear endpoint equations after multiplying by the other source constant to get

    C2 D V^2 - C5 A U^2 - C2 C5(d-c)UV
       + C2-C5+C2 C5(delta_2-delta_1)=0.

The four distinct monomials have fixed nonzero square coefficients, and only the constant coefficient varies with Delta. Thus Section 2 gives Delta>Z^eta for every fixed eta<1/5, eventually along any divergent family. The same conclusion holds with fixed M and lambda offsets, clearing denominators; the UV coefficient gains the factor M. If a coefficient happens to vanish, remove it, which only makes the small-coefficient lemma easier. No primality assumption was needed for this two-source elimination beyond deriving the exact equations and positivity; even a relaxed affine model satisfying the same equations is excluded in the stated near-synchronous regime.

## 4. Bounded five exponent, all extended rays binary (M)

Assume s=0 and r=k>=2. The five source and e are fixed, so T is fixed by e=e0+kT. This is the relevant family when X is bounded: the earlier fixed-X theorem bounds e, and one may pass to fixed e and its unique five forest. We still impose the fixed seed and common multiplier-total structure on the binary side; arbitrary bounded-X solutions need not have it.

Now V is fixed and B=M U V, and (1) divided by B^r becomes

    C2 prod_(i=1..r)(c_i-x-d_i) = K+B^(-r),                   (4)
    x=E/B, d_i=delta_i/B, K=A/(MV)^r>0.

Here the symbol d_i in this section denotes delta_i/B only (the fixed multiplier offsets in Section 1 are not used as d_i here). Suppose H->infinity and Delta<=B^eta for a fixed 0<=eta<1/(r+1). Extract a subsequence fixing one index with delta=0. Since all x,E_i/B belong to [0,1) and d_i=o(1), a subsequential limit theta in [0,1] satisfies C2 prod(c_i-theta)=K. The polynomial is positive and strictly decreasing on [0,1], so theta is unique and algebraic. In fact x->theta on the sequence. For each i put A_i'=c_i-theta>0 and omega_i=(1/A_i')/(sum_j 1/A_j'). These positive algebraic weights sum to 1.

First compare the product at x,d_i with the product at x,0. The fixed factors are bounded above and away from zero and the derivative of the latter product has magnitude bounded below by a positive constant on [0,1]. The mean value theorem and (4) give |x-theta|=O(Delta/B+B^(-r)). Expand the product about theta (or expand the logarithms, valid with all factors positive). Its constant term is K and its linear term is -K sum_i (x-theta+d_i)/A_i'; all higher-degree terms have magnitude O((Delta/B+B^(-r))^2). Multiplying the equation by B gives the exact asymptotic estimate

    | E-theta B + sum_i omega_i delta_i |
       <= C5' [(1+Delta)^2/B + B^(1-r)]
       = O(B^(2eta-1)).                                    (5)

Constants depend only on fixed data. The nonzero B^(-r) in (4) is indispensable in the following rational case. This is an ordinary uniform polynomial expansion, not an assumption about the distribution of prime labels.

If theta is rational, the weights are rational. The expression in (5) has fixed bounded denominator and tends to 0, since eta<1/(r+1)<=1/3. It must be exactly 0 for all sufficiently large points. Then sum_i (x-theta+d_i)/A_i'=0. The positive ratios 1-(x-theta+d_i)/A_i' have arithmetic mean 1, hence their product is <=1 by AM-GM. Equation (4) says that their product is 1+B^(-r)/K>1, contradiction. This also handles theta=0,1 and all delta_i=0; no step supposes irrationality of theta in advance.

If theta is irrational, reduce the list (delta_i,1) along subsequences as follows. Keep coordinate 1 and delete the fixed zero delta. Whenever a nontrivial fixed rational relation among the remaining variables and 1 holds on an infinite subsequence, restrict to that subsequence and solve for and delete a delta variable with nonzero coefficient. Preserve all deleted variables as fixed rational affine combinations of the retained ones by substitution. The process terminates after finitely many deletions, leaving l<=r-1 delta variables and 1 for which no fixed nontrivial rational relation holds on any infinite further subsequence. (If l=0, the same statement holds for 1 alone.) The weights in (5) can consequently be expressed as fixed algebraic linear coefficients on these l variables and 1.

Use the primitive integer vector (B,E,retained delta variables,1). Its height in the infinity norm equals B for large B because 0<=E<B, each retained delta <=B^eta<B, and the last entry 1 ensures primitivity. At infinity choose coordinate linear forms except replace the E coordinate by the linear form in (5), using the fixed algebraic coefficients after substitution. The forms are independent: the E coefficient of the replacement is 1. At 2 and 5 use all coordinate forms, again independent. Because B is a positive 2,5-smooth integer, B|B|_2|B|_5=1, and the local absolute values of all other integer coordinates at these finite places are at most 1. Consequently the product of these forms over the three places is

    O(B^(2eta-1) * B^(l eta)) = O(B^((l+2)eta-1)).

It is <=B^(-epsilon) for some epsilon>0 at large B since l+2<=r+1 and eta<1/(r+1). Schlickewei's theorem applies, producing a fixed nontrivial rational linear relation among the vector coordinates on an infinite subsequence. Divide by B and take the limit, using E/B->theta and delta/B->0, to get c_B+c_E theta=0. Irrationality of theta gives c_B=c_E=0. The remaining nontrivial relation on retained delta and 1 is excluded by their construction. Contradiction.

Thus, for every eta<1/(r+1) as above, an unbounded-a family in the specified class must eventually satisfy Delta>B^eta. In particular bounded Delta or a common multiplier word is impossible on several growing rays in this class, even with arbitrary depths. This proof also covers varying fixed-offset multipliers lambda_i, since only fixed positive C2,K appear in (4). When r=1, this expansion has a B^(1-r)=1 term and the argument would not work: use the existing one-high-chain irrationality/compactness theorem of reverse_ray_20261202 instead. The case r=0 has bounded a immediately because the binary forest is fixed.

## 5. Scope and unresolved cases (O)

Together Sections 3 and 4 rule out synchronized and sufficiently near-synchronized growing unary paths in a family with a fixed seed and fixed valuation offsets, in both the bounded-X and unbounded-X regimes. They permit arbitrary numbers of these paths and unbounded local charges where e grows. The positive-power separation is genuinely stronger than ruling out equal or bounded differences in affine errors; no constraint on intermediate words is needed. It is NOT a result for arbitrary many independent moving errors or for arbitrary changing skeletons. In particular:

- The number of growing paths or additional escaping leaf/branch vertices may be unbounded. A pointwise limit with finitely many leaves does not by itself prove the fixed-seed finite-extension assumption used here.
- Total valuations on different paths may have unbounded spreads.
- Even with the same accumulated valuations, affine errors can differ by a large power of B. The exact equations can then involve several independently moving coefficients, outside our small-coefficient lemma.
- A divergent family might have all the unbounded nodes in a different arrangement not covered by Sections 3–4.

No universal bound on Delta, J=L+S, X, or a has been obtained. This report therefore does not establish original H2, does not close an entire parity branch, and cannot be submitted as a complete proof. Existence statements in the structural classes are non-effective here; no concrete A for the unrestricted problem or for the classes has been computed using the Subspace Theorem. The arithmetic verifications below test the identities and bounds, not the transcendental theorem or primality of synthetic labels.

## 6. Reproducibility (C/P)

Primary audit.py (Python, SymPy 1.14): 11,312 exact recurrence steps, 2,745 scaled offsets, 18 symbolic resultant examples (258 nonzero terms), four symbolic checks including moving-offset degree, 1,600 local-product and height identities, 4,800 choices of omitted form, 800 rational stationary AM-GM controls. The resultant is normalized to the standard ordered Sylvester determinant convention (the first check encountered a sign convention difference for an interchanged degree order; no zero/nonzero claim depended on the sign).

Independent verify.py (standard library): 432 exact evaluations of the same resultants using independently constructed integer polynomials and Bareiss Sylvester determinants, 18 checks of the nonvanishing leading coefficient on U=0, 300 planted common-root controls, 13,564 separate recurrence steps using suffix products, 2,677 scaled offsets, 5,000 arbitrary small-coefficient height checks, 800 local-product identities, 2,400 omission choices, 3,239 determinants of independent form systems, and 1,000 rational stationary controls. Synthetic labels/roots are algebraic controls, not actual H2 solutions. The verification of all 18 resultants agrees exactly with the ordered symbolic polynomial. RUN.sh reruns both JSON files and verifies hashes. Actual replay results recorded, no claimed test of all integer possibilities by finite computation.

AffineRayArithmetic.lean contains elementary arithmetic lemmas only, no new axioms or sorry. Lean/lake unavailable in the execution environment, so this candidate has not been compiled, no kernel-accepted declaration or axiom audit, and it does not formalize the external Subspace Theorem or the full paper proof. No official submission, assignment, lease, beat/note or remote ledger changes. Append-only local pending ledger/index entries included.
