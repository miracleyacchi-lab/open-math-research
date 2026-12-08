# Packet degree profiles, optimal quotient chains, and diagonal limits

2026-12-08 JST. Independent continuation note for the root agent. Original literal H2 remains open. This note does not assert a new all-primitive polynomial cut theorem. Statements in Section 2 explicitly retain that as a premise where needed. All elementary statements below are proved for arbitrary integers, not extrapolated from controls.

## Sources and overlap

Read the complete available ledger by targeted search at main `b595734ad19fa1f9a2a4811d6fc5111cd3d101fe`, ledger blob `e23bc7fdf7b81710d8efd5cbc029f39e41895d2b`, and full local copies of:

- `Reports/polynomial-cut-20261208/PROOF.md`, blob `cae8b3eb459eaa396fd2ee104d0f32564ba11a88`: fixed-polynomial truncation alternative; full five-source odd-quotient law; disjoint quotient chain amplification.
- `Reports/arbitrary-packet-freezing-20261208/PROOF.md`, blob `99e88c5fe7365d3f4eaa9cd8246cde293799c05d`: arbitrary cuts and all fixed exponential scales.
- Earlier ledger records `weighted-order-mass-20261205`, `local-primitive-index-cap-20261205`, marked-mass concentration and adaptive-modulus were checked to avoid calling older degree, charge, or root lower bounds new. In particular, existing polynomial-scale lower bounds on largest roots do not conflict with subexponential root upper bounds here.

The current main report now proves the two-generator/grid scopes; the all-primitive premise below remains conditional beyond two distinct prime factors. The elementary assembly here is a sharp optimization of the latest chain bound, and a precise fixed-divisor/variable-divisor distinction. The simple cyclotomic magnitude estimate is background algebra, not a worldwide novelty claim.

## 1. A uniform root support bound needs no fixed-polynomial theorem

Let beta=2 or 5, N=bu with b a power of 2 and u odd, and x=beta^b. Every true ordinary source root divides one of the factors

    beta^N+1 = product_(d|u) Phi_(2d)(x).

For any odd d and x>=2,

    Phi_(2d)(x) = x^phi(d) product_(t|d)(1+x^(-t))^mu(d/t).

Therefore

    |log(Phi_(2d)(x)) - phi(d) log x|
       <= sum_(odd t>=1) log(1+x^(-t))
       < x/(x^2-1) <= 2/3 < log 2.

This uniform bound is already present in earlier primitive-source work; it is used here as background. Thus, uniformly in d and x,

    (1/2)x^phi(d) < Phi_(2d)(x) < 2x^phi(d).                 (1)

Since phi(d)<=phi(u) for d|u, every vertex p in the entire source forest satisfies

    p < 2 beta^(b phi(u)),
    log_beta(p)/N < phi(u)/u + log_beta(2)/N.                (2)

The ancestor relation is strictly decreasing in ordinary prime labels, so a descendant obeys its root's upper bound. No primality computation or bound on the forest size is used.

Consequently, along ANY actual source sequence N->infinity with phi(u)/u->0, every source-forest label is beta^o(N). This is compatible with the all-exponential-scale lower-mass laws: all normalized charge can lie below every fixed positive exponential scale. It supplies no contradiction and no absolute H2 bound.

More generally choose ANY odd K|N, not necessarily fixed, and put g=N/K. The identity with x=beta^g has degrees phi(d), d|K. Write lambda_d=phi(d)/K and D_d for each complete disjoint ordinary factor forest. If

    lambda_d + log_beta(2)/N <= t,

then the WHOLE D_d lies below beta^(tN). With I the set of such d and S(A) the smooth row charge of the global low prefix A, direct cross exponent c gives the effective bound

    log S(A)/(N log beta)
      >= sum_(d in I) lambda_d
           - (|I| log 2 + c log gamma)/(N log beta).        (3)

Proof: log S(D_d)=log Phi_(2d)(beta^g)-c_d log gamma+log F(D_d), log F>=0, and sum c_d<=c. This uses only (1) and disjointness. For beta=5 the direct cross exponent is c=1. For beta=2 it is zero unless N=2 mod4; in that case LTE gives c=v5(2^N+1)=1+v5(N), so c=O(log N). The error therefore tends to zero uniformly for all odd K|N as N->infinity, since tau(K)<=2 sqrt(K) and K<=N. This is a weaker but effective, variable-K statement; it must not be confused with the stronger fixed-K min-envelope below.

## 2. Totient profiles and valid diagonal assembly

For odd K define the partition of one

    lambda_d=phi(d)/K (d|K),
    E_K(t)=sum_(d|K) min(t,lambda_d),  t>=0.

Basic identities valid for every K:

    sum lambda_d=1,
    max lambda_d=phi(K)/K,
    E_K(t)=1 whenever t>=phi(K)/K.                          (4)

If a future result proves, for EACH d|K, the full fixed-polynomial cut law for Phi_(2d)(beta^g), then for fixed K and actual exponents N=Kg->infinity,

    liminf log S({p<=beta^(tN)})/(N log beta) >= E_K(t).     (5)

This is an assembly lemma, not a proof of its packet premises: apply each fixed factor law with local threshold Kt, divide by K, and add finitely many disjoint factors. For only some protected factors, apply (5) to their subcollection and retain the remaining forest separately.

The profiles refine under divisibility: if K|L, then

    E_K(t)<=E_L(t) for every t.                            (6)

Proof: the local q^a profile is the list 1/q^a and (q-1)q^(j-1)/q^a, 1<=j<=a. Passing from a to a+1 preserves the latter list after reindexing and splits its smallest entry 1/q^a into 1/q^(a+1) and (q-1)/q^(a+1). For a=0 this splits 1. The divisor profile is the tensor product of these prime-power profiles. Splitting a positive entry cannot decrease sum min(t,entry).

Suppose K_1|K_2|... are fixed odd integers and, for EACH fixed m, K_m divides all sufficiently late N_j. If (5) is available for each K_m, then

    liminf_j low_charge_j(t) >= sup_m E_(K_m)(t).           (7)

There is no interchange of a polynomial-dependent threshold with m: first fix m, take j->infinity, then take the supremum over m. If phi(K_m)/K_m->0, (7) gives limit 1 for every fixed t>0. That conclusion in this particular regime also follows directly from (2), because phi(u_j)/u_j<=phi(K_m)/K_m whenever K_m|u_j, and then m is fixed before j. One cannot replace K_m by an arbitrary moving K_j in (5) without additional uniform estimates. Formula (3) remains available for moving K_j.

An exact concentration statistic is

    V_K=sum lambda_d^2
       = product_(q^a || K) [(q-1)+2q^(-2a)]/(q+1).        (8)

This follows from sum_(j=0)^a phi(q^j)^2 = ((q-1)q^(2a)+2)/(q+1). It gives

    E_K(t)>=max(0,1-V_K/(4t)) for t>0,                    (9)

because (z-t)_+<=z^2/(4t). The purely supported low-degree mass sum_(lambda_d<=t)lambda_d is at least max(0,1-V_K/t). Both estimates are valid for arbitrary K, independently of whether (5)'s arithmetic premises are established.

## 3. Exact optimization of the already proved quotient-chain envelope

Let K=k_1...k_r, odd k_i>=3, and use the latest proved five-source quotient chain. Its degree weights are

    lambda_0=1/K,
    lambda_i=(k_i-1) product_(j<i)k_j / K, 1<=i<=r.

The known law gives the lower envelope F_chain(t)=sum_i min(t,lambda_i).

For fixed K, F_chain is simultaneously maximized for every t by splitting all composite k_i into primes and ordering the prime factors nonincreasingly (large primes at the inside/base end).

Splitting a composite step k=ab replaces a weight (ab-1)c by (a-1)c and a(b-1)c, with the same sum, so min-subadditivity proves improvement. For adjacent a<=b, the old pair is proportional to (a-1,a(b-1)); after swapping, it is (b-1,b(a-1)). Totals agree, the smaller entry increases and the larger decreases, so the pair becomes more balanced and the min sum cannot decrease. Repeated swaps prove the optimum.

There is also a sharp universal ceiling. If all k_i>=q>=3, define

    G_q(t)=sum_(j>=1) min(t,(q-1)/q^j)
          = inf_(m>=0) [m t+q^(-m)].                      (10)

Then

    F_chain(t)<=G_q(t).                                  (11)

To prove it, read the chain from its outside. Its descending weights have first-m sum 1-1/(k_r...k_(r-m+1)) >= 1-q^(-m). Thus for m<=r, F_chain(t)<=m t+q^(-m). For m>r, F_chain(t)<=(r+1)t<=m t+q^(-m). Taking the infimum proves (11). The equality formula (10) uses m=# {j>=1:(q-1)/q^j>t}; ties do not matter. Chains K=q^r approach the bound, and for every fixed t>0 equality holds for sufficiently large r.

For literal H2, gcd(e,105)=1: v2(e)<=2 by 8 not dividing e; an odd multiple of 3 is excluded by e=1 mod6, and its v2=1,2 cases by d=6,12. Multiples of 5 at v2=0,1,2 are excluded by d=5,10,20; multiples of 7 by d=7,14,28. Therefore every odd factor k_i in a five-source chain is at least 11 and

    F_chain(t)<=G_11(t).                                 (12)

For t<10/11, this ceiling is less than 1. Increasing the number of quotient factors alone does not force all mass below such a fixed exponential scale. This limitation applies to quotient-chain envelopes, not to arbitrary primitive-factor decompositions in Section 2.

## 4. Limits and useful next implication

The totient envelope can exceed the sharp chain ceiling, because an all-primitive decomposition refines the large outer quotient. The obstacle is the actual polynomial-cut statement for each primitive factor, not the assembly or a hidden failure of diagonal quantifiers. Even a full envelope with phi(u)/u->0 only describes subexponential prime labels. Older weighted-tree results prohibit polynomial label scales under small transfer but leave a broad superpolynomial/subexponential range. A new contradiction must constrain that remaining range or the actual transfer; the present note does neither.

No actual H2 witness, new Lean run, or absolute a/e/X cap is claimed. No remote changes were made by this subagent.
