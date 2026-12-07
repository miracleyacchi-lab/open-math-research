# Marked complement rigidity and derivative compactness (2026-12-07)

Paper-level partial result; exact H2 Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 unchanged, both e parities, e>=41 and every original filter in saved TARGET_H2.txt blob b9ea54b770ec502f2dc5884bfa3e4178546b9985 (Reports/prime-source-continuation-20261207). Start ledger blob 476de074781e71a3a68c3964ac00ff5b94e6d89a, LEDGER_SOURCE 2af18641bc79b67323f67bc34727402349b5560e, VERIFICATION bcec3ec0a1c0ed584594f683baf2ca583a594cfb, RESEARCH_WORKFLOW 31654a76c02d8d9d5108cc31f32268eb530e61c2. Targeted review, not all-archive reproof.

## 1. Exact normalization and inherited inputs

E: (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod p. Distinct ordinary primes outside 2,5 have complete rows p+1=2^h 5^w prod_child q, h>=1,w>=0, at most one parent. H,W are charge sums, F(S)=prod(1+1/p), R(S)=root product of a complete forest. R(S)F(S)=2^H5^W. D2,D5 are true source forests, c=v5(2^a+1), X=c+W(D2), Y=H(D5), T=5^X/2^Y. Exact H(D2)=a-Y, W(D5)=e-X, 1<T<2 and Y=floor(X log2 5), F(D2)=T/(1+2^-a), F(D5)=2/[T(1+5^-e)].

Inputs read in full relevant sections: [SOURCE_LIFT](../source-jacobian-20261207/SOURCE_LIFT.md) blob 3603a65750f7e8065cee6ae20b24cb7e4a0aa953 (epsilon_Z<197/24); [derivative-denominator](../derivative-denominator-20261207/PROOF.md) blob b062d633f902221b7f2a99e55b8438a0d346190b (epsilon_U<39/100, charged-root denominator); [charged-order-quadratic](../charged-order-quadratic-20261205/PROOF.md) blob d1078203b3ba69b27e8f7e42204b5361d77cb6a5 (a*2^v2(a)<=B^2 for maximum charged true-root half-order B, including10); [prime-reuse-ray](../prime-reuse-ray-20261206/PROOF.md) blob 282432a4082dcc0fdeccf5737f66f5b0470d9c18 (arbitrary infinite path p_(i+1)=m_i p_i-1 of distinct primes, m_i>=2 integers, has irrational limiting F; m_i may include side-root factors); [charge-footprint](../charge-footprint-20261207/PROOF.md) blob a587debed554c85a897d5a1895c0d93f71fedfc1. These are prior paper lemmas, not assumed formalized. No re-count of prior results.

## 2. Marked complement and source-scale separation (arbitrary marks, arbitrary forest size)

For nonempty M subset S with positive integer weights b_v and A_v the path from v to its true root, including both endpoints, define Z_M=sum b_v/F(S minus A_v)=(sum b_v F(A_v))/F(S). Put m_H=min_M H(A_v), m_W=min_M W(A_v). The complement of a path is downward closed (a parent of any path vertex lies on the path), hence a union of complete subtrees; inverse abundance is an integer root product divided by 2^(H-H(A_v))5^(W-W(A_v)). Therefore den Z_M divides 2^(H-m_H)5^(W-m_W). Minima can occur at different vertices. Arbitrary root count, depth, marks, width, branching, leaves and charge allowed; empty complement has inverse abundance1.

For rational R=U/V>0 in lowest terms, Z_M!=R gives |Z_M-R|>=2^m_H 5^m_W/(V 2^H5^W). Exact source identities give 2^H(D2)5^W(D2)=2^a T/5^c and 2^H(D5)5^W(D5)=5^e/T. Thus

    2^a |Z_M(D2)-R| >= 5^c 2^m_H 5^m_W/(V T),
    5^e |Z_M(D5)-R| >= T 2^m_H 5^m_W/V.

For nonzero error <=K*beta^-n with fixed K,R, binary requires 2^m_H 5^(m_W+c)<2KV, five requires 2^m_H 5^m_W<KV. No X dependence in these bounds, no nesting or fixed marks/weights premise. Exact equality excluded explicitly.

Moreover for ANY such sequence with n->infinity, nonzero error O(beta^-n) to a real limit and 2^m_H 5^m_W>=beta^(delta*n) infinitely often (0<delta<1), the limit is transcendental. Rational case above. Reduced denominators are 2,5-smooth, <=2 beta^((1-delta)n). Choose eta>0 with (1+eta)(1-delta)<1; infinitely many distinct approximants of error <q^(-1-eta) contradict Ridout for algebraic irrational limit. Reference: Bugeaud, JTNB23(2011) p37, https://www.numdam.org/item/10.5802/jtnb.749.pdf , visually checked theorem. No effective threshold; source-scale convergence remains an additional premise.

## 3. All-width nested derivative irrationality at bounded X

Actual literal-H2 D2,j nested increasingly, a_j->infinity, X_j bounded. F(D2,j) converges monotonically, hence T_j=F(D2,j)(1+2^-a_j) converges; finite T values imply X,Y fixed eventually. W(D2,j)=X-c_j nondecreasing bounded => eventually constant, all positively charged labels fixed. Limit union D_infty has F(D_infty)=T. A fixed charged vertex is active if its ancestor path gains infinitely many ancestors. If none active, charged true-root labels stabilize, and inherited charged-order theorem bounds a, contradiction. Thus active set M finite nonempty and m_H,j->infinity. No bound on pure leaves, branches, roots, depth or side attachments.

For active v, C_v,j=D2,j minus A_v,j is increasing because a previously present vertex's intrinsic descendants cannot change. C_v,infty must be infinite: otherwise the infinite distinct-prime path would have rational abundance T/F(C_v,infty), contradicting prior prime-reuse theorem. For arbitrary positive integer b_v on active vertices, Z_j=sum b_v/F(C_v,j)>Z_*=sum b_v/F(C_v,infty)>0. Also F(C_v,infty)/F(C_v,j)-1<=F(D_infty)/F(D2,j)-1=2^-a_j. Therefore 0<Z_j-Z_*<=Z_*2^-a_j. If Z_*=U/V rational, section2 gives 2^m_H,j 5^(m_W,j+c)<2U, contradiction. Every positive rational linear combination of limiting active path abundances is irrational (scale weights, multiply by rational T). No signed combination claim.

epsilon_U(D2,j)=sum w_v(F(A_v,j)-1), inactive contributions and total charge subtraction eventually fixed; active sum = F(D2,j) Z_j for b_v=w_v. Hence its limit is irrational. If limsup m_H,j/a_j>0 it is transcendental by section2. This removes the bounded-leaf/unary-tail restriction from this derivative conclusion; arbitrary branching on the active paths is allowed. Does not prove the derivative limit is rational or algebraic, nor exclude all such sequences. Irrational/transcendental limits are not contradictions.

## 4. Uniform derivative truncation and general limit interface

For T_p the complete descendant subtree, E_U(p)=epsilon_U(T_p), E_Z(p)=epsilon_Z(T_p), W_p,H_p its charge sums. Exact row derivative recursion:
E_U(p)=sum_child E_U(q)+(W_p+sum_child E_U(q))/p, and analog with H,E_Z. Sum over roots telescopes into nonnegative intrinsic vertex increments. S_<=R downward closed; low increments exactly unchanged, so difference equals sum of high increments including ancestor effects on low marks.

Induction: 2*5^W_p<=p+1 since each child q>=5^W_q, and 2^H_p<=p^2 since 2^H_p<=2^h prod q^2 <=(p+1)^2/2<=p^2 for p>=3. Select one child per nonleaf to partition into disjoint ascending paths from distinct actual leaves ell=2^h5^w-1. Each path meets shell (2^j,2^(j+1)] at most once by parent>=2p-1 and odd labels. Starting leaves satisfy h+2w<=j+1; count<=floor((j+2)^2/4). In shell W_p<=j/2 (2*5^W_p<=p+1<=2^(j+1)), H_p<=2(j+1). Inherited child-forest excesses <1/2 and <9 give U increment <(j+1)/(2*2^j), Z increment <(2j+11)/2^j. Sum for j>=m, R=2^m,m>=1:

0<=epsilon_U(S)-epsilon_U(S_<=R)<B(m)=(m^3+8m^2+27m+40)/(4*2^m),
0<=epsilon_Z(S)-epsilon_Z(S_<=R)<C(m)=(2m^3+25m^2+108m+179)/(2*2^m).

Recurrences B(m)-B(m+1)=(m+2)^2(m+1)/(8*2^m), C(m)-C(m+1)=(m+2)^2(2m+11)/(4*2^m), and limits0 certify sums. No prime enumeration for tails or bounds on H,W. By pointwise diagonal compactness, both derivative values converge along any pointwise stabilized sequence (both colors if desired); finite truncations intrinsic. epsilon_U limit zero iff all charged labels escape. If limiting total positive charge finite and exactly one infinite connected component has a positive charge, epsilon_U limit irrational: all finitely many charged vertices in that component have ancestor paths merging at a common r, so weighted path sum equals positive rational times irrational infinite-tail abundance; finite charged components contribute rationally. Includes unbounded X with finite surviving charge. Infinite charged components in general may be multiple, and finite limiting component roots can have escaping parents in finite hosts.

## 5. Status

Both arbitrary bounded-X and unbounded-X families still open; source-scale convergence and algebraicity not established for arbitrary sequences. No bound on charged true-root denominator, original a bound or completion percentage increase. Previous arithmetic helper CI run47764089628 job146445135595 verified commit5b1548d4850e65ac58bd913a5f4448e6fdaa2893 success incl pins, build, explicit root leanchecker, axioms and verified commit; both ChargeFootprintArithmetic declarations depend only on propext, Classical.choice, Quot.sound. New helpers only arithmetic, no local Lean/Lake. Verification counts in adjacent JSON; full expanded proof, scripts and SHA256 locally. No new actual H2 witness, official checker/submission, old repository, assignment/lease or automation change.
