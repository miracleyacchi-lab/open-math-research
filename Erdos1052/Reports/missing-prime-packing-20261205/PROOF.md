# Missing-prime residue packing (2026-12-05)
M: paper deduction using inherited forest estimates and Matveev. C: exact finite regressions. P: Lean arithmetic candidate. O: original H2 open. Exact target blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. Start ledger 505e87182dfcb26107de6a6e39ec55aae94e3556. Not archive-wide reproof or a literature-priority claim.

## Theorem
For positive a,e and distinct ordinary primes P outside {2,5} satisfying exact E,
(2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod p,
let D2,D5 be the disjoint complete source forests, X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1), a=b*u with b=2^k and u odd. Then uniformly in ALL parities and every epsilon>0,
tau(u)=O_epsilon(log(X+2)^(2+epsilon)).
This matches the inherited five-source bound and removes the extra min(log X,v3(a),v5(a)) factor from the concurrent refined binary divisor theorem. Not an absolute exponent bound.

## Inherited facts (precise references)
[Refined divisor packing](../refined-binary-divisor-parity-20261205/PROOF.md), blob 60a47181e8b1661f3019d3527575d0a7cbff8276, sections 2--6; [logarithmic packing](../logarithmic-divisor-packing-20261205/PROOF.md), blob bfbd2bc5b8075a094da64aea486106327502bf3b; [unsigned packet cover](../unsigned-packet-cover-20261204/PROOF.md), blob 47fea98078bfa3ef1c892f481de3eb9278b06d9c. Matveev two-log specialization as cited in refined proof (Evertse ch.5 Theorem 5.4). No new formal verification of this input.

For an actual binary group Q=Phi_(2R)(2^m), R odd squarefree, with ordinary forest S and total cross charge W, set f=Q/2^(m phi(R)), T=fF(S)=5^W/2^z. F(P)<2, W<=X. For m>=7,x=2^-m, sign(f-1)=mu(R), |f-1|<2x, negative leading has 1-x<f<1-x+2x^2. Set B=4X+4,K=2^32,M0=K(bitlength(B)+2)+4. For any M>=M0, W>0 and m>=M imply |T-1|>g=2^(4-M), T>1+g, F(S)-1>g/2. Each such group must contain a distinct smooth leaf ell+1=2^h5^w<=2^(2M), since otherwise the sum of path weights <=(5/2)(2M+1)2^(-2M)<g/4. Thus at most J=2M(M+1) charged groups. Positive leading with W=0 gives T=2 and F>sqrt(2), hence at most one exception. Write Z=J+1.

For fixed X replace M0 by the least M>=7 with 2^(4-M)<min_(1<=w<=X,z integer)|5^w/2^z-1|, checking only floor/ceil(log2(5^w)) by monotonicity. The same gap argument applies to all larger M. Pure negative groups have T=1, Mersenne leaves with prime exponent h>m. If m+1 composite then h>=m+2, h odd, sum of leaf weights <=2x/3, F<=1/(1-2x/3), contradicting F>1/(1-x+2x^2). Thus pure negative requires m+1 prime. The prior first-parent lemma also excludes m even with m=6 mod10. Hence negative pure impossible at m=2 mod3, m=4 mod5 or m=6 mod10. For k=0,1 every high negative group is excluded by refined section 4 (signed factorization in k=1).

## Tensor cut and pairing
For u=prod q^j, choose d0=prod q^c|u. On each axis group 0..c in one cell, higher i in singleton cells. L=j-c, G=prod(L+1), tau(u)<=tau(d0)G. Actual group is Phi_(2R)(2^(bA)), R product of singleton axes, A=d0 prod q^offset with offset list 0,0,1,...,L-1 (inactive axis just 0). For v>=M choose d0|v >=M with tau(d0)<=D where D=max(2,max_(1<=t<M^2)tau(t)): one prime >=M or multiply factors until first crossing M, which stays below M^2. If v<M then tau(v)<=D.

For any q|u with u/q>=M use cut from u/q; q axis active. Pair prefix and first singleton, fixing other cells. Exactly one positive leading per pair, so G/(L_q+1)<=Z. Therefore tau(u)<=DZ(j_q+1). If u/q<M, tau(u)<=2D.

## Missing-prime lemma
Fix N>=2, first N odd primes up to P*, take M>=P*+1 also. L*=4+ceil(log_3 M).
(A) If all N divide u, take least j among them, v=j+1. v^N<=tau(u). By pairing either tau<=2D or tau^(N-1)<=(DZ)^N.
(B) Let ell be the first missing odd prime. For ell>=5, all smaller odd primes generate F_ell^*: ell=5 via 3; ell>=7 their subgroup contains all (ell-1)/2 odd residues by factorization, hence if proper equals this set. An odd r in (ell/3,2ell/3) exists and 3r-ell is positive even <ell, a contradiction. A greedy generating subset Q has t<=floor(log2(ell-1)), since every enlargement at least doubles. For ell=3 and 5|u take Q={5}. If some q in Q has j_q<ell-1, pairing gives tau<=max(2D,DZ(ell-1)). Else reserve R0=prod_Q q^(ell-1). If u/R0<M then tau<=D ell^t. Else cut from u/R0 so every selected L_q>=ell-1. For d=ord_ell(q), each residue in offset list occurs at least floor(L/d) times and L+1<=(floor(L/d)+1)d, so each element of cyclic subgroup has probability >=1/(2d). Independent cell choices on selected axes dominate half-uniform measures on their subgroups; convolution of uniforms on two subgroups in an abelian group is uniform on their product (constant representation count |intersection|). Consequently conditional on arbitrary other axes, m is uniform-minorized by 2^-t on F_ell^*. At least G/(2^t(ell-1)) cells have m=-1 mod ell; m>=M>ell makes m+1 composite, so all charged except possible single positive exception. G<=(ell-1)^2 Z, tau<=D Z(ell-1)^2.
(C) If neither 3 nor 5 divides u, k=0,1 use inherited high negative exclusion. For k>=2 use square cut d0=1 if b>=M, or q^c with least even c<=j_q such that bq^c>=M if available. tau(d0)<=L*. Every offset distribution has even mass >=odd mass, so positive quadratic character on A occurs with probability >=1/2 (multiply signed biases); d0 square. For odd k use mod3, b=2, giving m=2 mod3; for even k use mod5, b square, giving m=1 or4 mod5, thus m=6 mod10 or4 mod5. All these groups charged or single exception, G<=2Z. If no square cut, all j_q+1<=L*, and generic cut plus pairing gives G<=Z L* or G=1. Small u<M covered by D. Hence tau<=2DZL*.

## Explicit upper bound
tau(u)<=max(2DZL*,DZ(P*-1)^2,D(P*)^floor(log2(P*-1)),ceil(((DZ)^N)^(1/(N-1)))).
For every eta>0 elementary tau(t)=O_eta(t^(eta/2)) implies D=O_eta(M^eta). Proof: j+1<=p^(eta*j/2) for sufficiently large p, finite product of suprema for smaller primes. Choose fixed N large and eta small so (2+eta)N/(N-1)<2+epsilon, take M=max(M0,P*+1)=O_N(log(X+2)). Z=O(M^2), L*=O(log M), all terms O_epsilon(log(X+2)^(2+epsilon)).
Bounded X: finitely many odd multiplicity patterns, not prime magnitudes nor dyadic part. Unbounded X: polylogarithmic divisor complexity but no cap on X. Large prime exponent still tau=2. Neither divergent branch closed; no progress-percentage increase. No official checker/submission, role/lease/beat/note or old repo operation.
