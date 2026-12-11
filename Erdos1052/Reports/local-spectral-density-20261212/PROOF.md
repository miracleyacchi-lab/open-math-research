# Erdős 1052 — bounded-leaf local spectral gaps and direct cumulative-charge frontier (2026-12-12 JST)

Status: paper-level partial theorem; no official node closure or Lean/kernel/official checker. Exact R2 definitions reread, blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6; all original filters and both parities retained. Targeted review of current ledger, reverse-charge-coefficient-20261206, phase-return-gaps, residue-word-return, recurrent-cycle-translation and optimal-phase-basis reports. The December 6 antichain formula, cofactor gap identity and shielding are inherited; the leaf-count coefficient majorant and local density deduction refine those bounds. Direct frontier theorem uses the classical rational abundance gap in subtree-charge order, not a new claim of that elementary gap's discovery. No exhaustive archive reproof, current lease/tree audit, or worldwide priority assertion.

## 1. Binary local source and notation
Exact E: (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod p, p distinct ordinary primes outside {2,5}. Choose Q=2^n+1 or Q=(2^n+1)/(2^m+1), m>=1, n/m odd>=3, dividing the binary source. For the first case write m=0 and baseline A=1; otherwise A=2^m+1. Take a nonempty collection of disjoint complete ordinary descendant trees rooted at some ordinary prime divisors of Q. Let F(S)=prod_{p in S}(1+1/p), C=Q/prod roots (positive odd integer), h_v=v2(p_v+1)>=1, w_v=v5(p_v+1), H=sum h_v, W=sum w_v, H_v,W_v subtree sums, L actual leaves. Exact cancellation gives Q F(S)=C*2^H*5^W. Put M=C*5^W, N=H+m, D=n-N, kappa=1 for full source and 2 for quotient. If C>1 or W>0, M>=3 and F(S)<2 imply M<3*2^D and D>=1. The selected trees can be a proper subset of a genuine packet; all other charges unrestricted.

## 2. Leaf-sensitive majorant
Recursively P_v(Z)=5^w_v Z^h_v prod_child P_c(Z)-1; P=prod roots P_v, deg P=H, P(2)=prod roots. Reverse normalized polynomial A_v(Z)=Z^H_v P_v(1/Z)/5^W_v satisfies A_v=prod_child A_c-Z^H_v/5^W_v. Thus A_F=prod roots A_v is the signed antichain sum of monomials Z^(sum H_v)/5^(sum W_v). Partition forest into L disjoint ascending paths by choosing one child at each nonleaf. Every antichain meets each path at most once; H_v strictly increases up each path. If B=P (full source) or (1+Z^m)P (quotient), R=Z^N B(1/Z)/5^W, write b_j=[Z^j]R. Support includes 0,N; C B(2)=2^n+1. Coefficientwise domination by independent path selections yields

  |b_j| <= kappa binom(j+L-1,L-1),
  sum |b_j| z^j <= kappa/(1-z)^L, 0<z<1.

Indeed each path factor is coefficientwise bounded by 1+Z+Z^2+...; denominators only decrease absolute values. No cap on number of vertices, degree, or cross charge. Vandermonde and sum_{k>=0}binom(k,i)2^-k=2 give the exact tail majorant

  sum_{j>=v}|b_j|2^-j <= kappa*2^(1-v)*sum_{i=0}^{L-1}binom(v+L-1,i). (1)

## 3. Logarithmic local protected gaps
Let u<v be consecutive support degrees of R, g=v-u. J=C sum_{j>=v} [Z^(N-j)]B * 2^(N-j) satisfies J=1 mod 2^(N-u). Inherited protection: C>1 guarantees J!=1. If C=1,W>0, let Hcross be sum of subtree H_v over first positive-w vertices on each root-downward path. For u<Hcross every term through degree u of the integer reverse polynomial 5^W R has coefficient divisible by 5 (to omit all foreign charges an antichain must cover those first positive subtrees). Then J=2^n+1 mod5 !=1, so also protected. No claim that all other gaps are protected.

For protected gaps, |J|>=2^(N-u)-1 >=2^(N-u)/2. The weighted norm gives, for z>=3/4,
  (2z)^(g-D) < 6 kappa z^(-(u+D))(1-z)^(-L).
Put t0=u+D>=1 and z=(t0+2)/(t0+3). Since log2(2z)>1/2, t0 log2(1/z)<2 and log2(6 kappa)<4, g<D+12+2L log2(t0+3). Hence v+L <= (3L+6)(t0+3). Applying (1) to the same J yields
  2^(g-D) <12 kappa sum_{i=0}^{L-1}binom(v+L-1,i)
          <=12 kappa L (v+L)^(L-1).
Consequently the explicit new bound is
  g < D+log2(12 kappa L)+(L-1)log2((3L+6)(u+D+3)). (2)
This improves the old D+60(u+D+1)^(2/3) for fixed L at large local positions; not a blanket improvement when L grows. Exact bound (1) also gives a usable endpoint-dependent estimate. For five-side reverse antichain sums, each path's cumulative dyadic charge grows at least one, so unweighted norm <=2^L; closely related to earlier active-width estimates, not separately claimed new.

## 4. Local density of cumulative subtree heights
For any integer 1<=t<=N such that every gap starting below t is protected (C>1, or C=1,W>0,t<=Hcross), let n_i(t) count vertices v on the i-th selected path with H_v<t. The number of support positions below t is <= kappa prod_i(1+n_i(t)): every antichain degree below t uses only those vertices and possibly the baseline shift. The gaps starting below t cover [0,t], so (2) implies
  t < kappa G_L(D,t) prod_i(1+n_i(t)),
  G_L(D,t)=D+log2(12 kappa L)+(L-1)log2((3L+6)(t+D+3)). (3)
For fixed L,D this forces a path with n_i(t)+1 >> (t/log(t+2))^(1/L), uniformly over all protected scales, even when total source exponent is much larger than t. Every such vertex p satisfies p<=2^H_p 5^W_p<=2^t5^W. If for every path n_i(t)+1<=A_0(1+t)^alpha_i, sum alpha_i<=1-delta for fixed delta>0 and uniform A_0, (3) effectively bounds t. For the entire binary source with direct factor 5 and fixed X, D=Y=floor(X log2 5), N=a-Y, hence gives effective a bound at fixed leaves and uniformly sparse path spectra. If C=1 and X>0, the same sparsity assumption bounds Hcross and hence confines all positive five-charge vertices below a bounded label; it does not bound the pure ancestors. The density constraint is not a proof that arbitrary actual prime paths have sparse spectra.

## 5. Direct cumulative-charge frontier, no protected-gap premise
A separate argument covers both source parities and C=1. More generally let beta>=2 be a prime hub, Q=(beta^n+1)/A with A=1 or beta^m+1, m<n odd quotient, selected complete descendant trees as above, ordinary vertices odd, even row multipliers. Let H denote total own-base charge, M denote direct cofactor times product of all foreign charges, Q F=beta^H M, F<2, H<=n. For an odd source in a general UPN or a binary source with at least one other odd hub the full-source H<=n holds; for a local selected packet it follows when M>=2 from Q F<2(beta^n+1)/A (or assume H<=n explicitly). Set tau=beta^(n-H)/(AM)=F^{-1}/(1+beta^-n), so 0<tau<1. For any proper downward-closed subset S0, let H0=sum own charges in S0 and h_*=min_{v notin S0}H_v. Exact subtree cancellation expresses F(S0)^-1 with denominator dividing beta^H0 M, hence
  F(S0)^-1-tau >= 1/(beta^H0 AM),
strict positivity because F(S0)<=F and F^-1>tau.
On each ascending path the omitted vertices form a suffix. At its first omitted vertex p, the full subtree smooth mass p F(T_p)>=beta^h_*; from one vertex to the next this mass grows by at least 2 (even row multiplier and all other subtree masses >=1). F(T_p)<2 then gives sum_{v omitted}1/(p_v+1)<4 L beta^-h_*. Also tau beta^-n<beta^-h_* since h_*<=H<=n. The elementary product inequality 1-prod(1-x_i)<=sum x_i gives
  F(S0)^-1-tau <= sum_{omitted}1/(p+1)+tau beta^-n <(4L+1)beta^-h_*.
Therefore
  beta^h_* < (4L+1)AM beta^H0. (4)
This does not depend on any polynomial coefficient protection or C>1. General moving foreign alphabet is allowed because the partial foreign product divides M. For full single-five binary source, M=5^X, A=1 and H=a-Y, so h_*<H0+X log2(5)+log2(4L+1).

## 6. Explicit all-parity sparse relative-growth finiteness
Let K=ceil(log_beta((4L+1)AM)), a positive integer. Order vertices by subtree height H_v with descendants preceding ancestors on ties (valid because heights are nondecreasing upwards). Every prefix is downward closed. Let z_i=K+last included subtree height on path i (K initially). The sum of included row heights is <=sum_i(z_i-K), because each path's included row heights are part of the last vertex's subtree. On adding the next vertex, (4) says its path value changes to z_i'<sum_j z_j+(2-L)K. For L>=2 this is <=sum_j z_j; for L=1 it is <=2z_1. Other coordinates unchanged; z_i'>=z_i. Thus total sum after each update is strictly <2 times the old sum (also for L=1). Initial sum LK and product K^L. If n_v is the number of ordinary vertices, AM-GM gives final product <K^L 2^(L n_v). Count B slow updates, defined by z_i'/z_i<2^(L+1), with first vertex of each path counted against initial K. All other updates multiply product by at least 2^(L+1), so
  n_v < (L+1) B,  H < L K 2^((L+1) B). (5)
For the full binary source this gives a<Y+LK 2^((L+1)B), valid even when v5(2^a+1)=0. If L,X,B are uniformly bounded, the exponent a is effectively bounded. The number of components is <=a+2 by v2 balance; fixed-component finiteness follows by the standard diagonal product argument (Subbarao-Warren 1966). A divergent family with fixed L and X therefore has unbounded slow updates, at least 1/(L+1) of all vertices. This excludes geometric-supergrowth classes but does not bound B: slow updates include unit steps, so this does NOT bound the official internal-exception count K_R2. It is not equivalent to the original H2. Empty forest has H=0 and a=Y. Neither arbitrary long pure paths nor arbitrary positive-charge paths are excluded.

## 7. Verification and limitations
Exact Python/SymPy check.py ran twice with identical output in check.log: 720 synthetic trees, 7693 recursive reverse identities, 27561 coefficient controls, 3868 weighted norms, 242 local source subsets (not H2 solutions), 1551 protected gap controls, 2432 local density controls, 844 direct frontier controls, 9180 Vandermonde, 612 finite tail comparisons, 5 known UPNs. The checker retains 5 unprotected exact returns, not assumed absent. Also explored modular SCC pruning of multiplier alphabet {2,32}: after primes 3,5,7,11,13,17,19,23 retained 674856 vertices/776475 internal labeled edges in 4 strict SCCs. This state-limited exploration did not exclude the alphabet; no mathematical conclusion from failure. Finite tests are not proof of universal statements. No official node closure, Lean kernel or checker, or full prior audit. Source: https://www.erdosproblems.com/1052 (still open); https://erdosproblemaday.com/report/1052; Subbarao-Warren DOI 10.4153/CMB-1966-018-4; previous proof at ../reverse-charge-coefficient-20261206/PROOF.md.
