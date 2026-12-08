# Global structural audit and consequences of the all-cut theorem

2026-12-08 JST. Mathematical derivations for parent review. Original literal H2 remains open. No remote mutation.

## Sources and overlap

Current baseline main b595734ad19fa1f9a2a4811d6fc5111cd3d101fe; ledger e23bc7fdf7b81710d8efd5cbc029f39e41895d2b, full text searched locally. Read local arbitrary-packet-freezing-20261208/PROOF.md (blob 99e88c5fe7365d3f4eaa9cd8246cde293799c05d) and fixed-polynomial/hierarchical reports. Retrieved and read the full older CONCENTRATION.md, blob 764d04eaa631525f2b079f34256546afcad28943. Targeted original ledger entries for signed-truncation-frontier, cumulative-charge-frontier, joint-charge-elimination, pure chains, support closure, and bounded-transfer escape were compared; this is not an independent reproof of all archived mathematics.

CONCENTRATION already proves, for fixed k, a combined-multiplier cumulative fraction 1-2^(-k) on the five source, and binary source under a separating direct factor or an untouched root subtree. It also explicitly proves log p+log M_p <=(1+o(1)) times the source logarithm in the separating-factor scopes. Those principles must not be counted as newly discovered. The more recent all-cut theorem extends the available consequences to all binary sources, including direct factor 1 with every root marked. The exact five-own-valuation rank inequalities W_k+w_k<=e in signed-truncation-frontier/cumulative-charge-frontier are stronger than the asymptotic statements below when only five valuations are in question.

## 1. A simultaneous subset inequality

For an actual source beta^N+1, let D be its complete ordinary prime forest, beta=2 or 5, gamma the other. Every row is

    p+1 = M_p product(children q),  M_p=2^h_p 5^w_p >=2.

Let S(A)=product_(p in A) M_p. The actual full-source telescope gives

    S(D)=(beta^N+1)F(D)/gamma^c < 3 beta^N,

using F(D)<2 and beta^N>=2. Every descendant label is at most a source root and hence at most beta^N+1.

For each p in D, define the downward prefix F_p={q in D:q<p}, its boundary root product T_p, and

    m_p=min(beta^N,p+1),
    E_D=max(1,max_(p in D) m_p/T_p).

The boundary product is 1 for the empty prefix. This is an exact finite rational quantity. The uniform all-cut theorem implies

    log E_D = o(N)

uniformly over all actual source forests as N tends to infinity: a subsequence violating this would supply forbidden deficient cuts. No effective threshold is inherited.

For EVERY nonempty row subset A, with no bound on its cardinality, put p_*=min A. The prefix F_(p_*) is disjoint from A and has no outgoing children. Consequently S(F)=T_p F(F)>=T_p>=m_p/E_D. Also p_*+1<=2 beta^N, so m_p>= (p_*+1)/2. Hence

    (p_*+1) product_(p in A) M_p < 6 E_D beta^N.             (1)

This finite inequality follows only from the telescope and the definition of E_D. Combining with the cited all-cut theorem makes its factor E_D subexponential, simultaneously for every subset. Thus for every epsilon>0 there is an ineffective N_epsilon such that, for every actual source N>=N_epsilon and every nonempty A,

    log(p_*+1)+sum_(p in A)log M_p
       <=(1+epsilon)N log beta+log6.                         (2)

The same threshold serves all A and all cardinalities.

## 2. All-rank combined-charge hyperplanes

Sort all row multipliers M_1>=...>=M_K, where K may grow arbitrarily. Let B=N log beta+log(6E_D), x_i=log M_i, S_k=sum_(i<=k)x_i. Since each row label p_i+1>=M_i, selecting the k largest multipliers in (1) gives the exact finite inequality

    S_k+x_k <= B                      for every 1<=k<=K.    (3)

It follows that x_k<=B/(k+1), and by 2S_k<=B+S_(k-1),

    S_k <=(1-2^(-k))B.

The significant additional facets are (3), beyond just the older cumulative fractions. For example, normalized charges x_1=x_2=3/8 satisfy the old k=1,2 cumulative fractions but violate S_2+x_2<=1. This arithmetic profile is not asserted realizable. Uniformity in k of the cumulative fraction alone should not be oversold: large k can often be handled by the trivial total bound, and old fixed-k estimates already imply a uniform small-error version by choosing a fixed cutoff rank. The more precise hyperplane and removal of the binary separating-factor premise are the defensible corollaries.

This does not supersede the exact error-free inequalities for own five valuations; it is a combined two-prime charge assertion with an ineffective o(N) error.

## 3. Vertex / children tradeoff

Taking A={p} gives

    (p+1) M_p < 6 E_D beta^N.                              (4)

If J_p is the product of the ordinary children, M_p=(p+1)/J_p, so

    J_p > (p+1)^2/(6 E_D beta^N).                          (5)

For a source sequence and selected vertex with log_beta(p+1)/N -> lambda, the normalized combined row charge mu obeys lambda+mu<=1. If lambda>1/2, its child product must carry at least (2lambda-1)N log beta+o(N). A leaf satisfies (p+1)^2<6E_D beta^N, so every leaf label is at most beta^((1/2+o(1))N), uniformly.

These statements are already implicit in older CONCENTRATION within its separating-factor scopes. Here the all-cut theorem makes them available uniformly in the remaining binary scope.

## 4. Why iteration does not presently prove H2

The child-product lower bound is a lower resource bound. It does not constrain the number of ordinary children, and does not force any one child to carry a fixed fraction if the number of children grows. If the number is bounded by j, at least one child has logarithmic scale at least (2lambda-1)/j; that is conditional on j.

Nor does following one child force termination within a uniform number of steps. A succession of rows with individually subexponential multipliers can retain nearly the same normalized prime-label scale along a long path. Existing pure-chain modular and private-prefix theorems exclude some fixed words or recurrent patterns, but give no applicable uniform bound on the number of all such genuine prime rows in an arbitrary source forest. It would be invalid to replace this missing conclusion by a bounded-depth assumption.

The all-cut law and the old concentration results allow mass that is distributed over an increasing number of rows, or pushed below every fixed positive exponential scale. Distinct smooth leaves constrain the leaf supply, but alone do not control internal pure paths. The known local prime-row witnesses and integer-label countermodels in the ledger prohibit treating local congruence compatibility as full-source realizability or as evidence for a global cap.

No two-source argument was found that turns (1)-(5) into an absolute bound on a,e,X or source forest complexity. These are transparent corollaries/diagnostics of the recent all-cut theorem, not a separate proof of it or an H2 solution.
