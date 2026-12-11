# Normal-order support of actual leaves: quantitative minimum-hub escape

2026-12-11 JST. Paper-level, conditional on the previously proved paper-level pure-forest gap (not an assumption on solutions). No Lean kernel claim. Initial main 6c955ff926e054827a809dc495b917cc1d9eabfd.

## Statements

Let n be a unitary perfect number, a=v_2(n), R={odd primes q: f_q=v_q(n)>=2}, Q=min R when R is nonempty. Ordinary primes have exponent one and odd base. Exact valuation balance gives each ordinary prime a unique supplier. The directed ordinary forest has edges from p to its ordinary factors of p+1. Actual leaves l have l+1 supported on {2} union R. Put d(l)=omega(oddpart(l+1)), t(x)=ln ln x, b_±(x)=t(x) ± 2 sqrt(t(x) ln t(x)) for sufficiently large x. Mixed leaves have d>=1. Normal leaves satisfy b_-(l)<=d(l)<=b_+(l).

There exists an absolute Q0 such that for Q>=Q0:
(a) sum_{normal mixed leaves} 1/(l-1) >= 2^(-38);
(b) L <= a+1 and L >= 2^(-38) Q^{b_-(Q)};
(c) sum_{q in R}(1+ln f_q)/q >= 2^(-38) b_-(Q).
In particular every sequence Q->infinity satisfies liminf ln(a+1)/(ln Q ln ln Q)>=1. This strengthens the previously recorded superpolynomial escape in mixed-leaf-frontier-20261210/PROOF.md, which handled each fixed power separately. No bound on |R|, the exponents, L or internal exceptions is assumed. This is not a uniform upper bound on a.

For any infinite distinct UPN sequence with a finite stabilized persistent core C of prime-power components (after diagonal extraction), F(C)=prod_{x in C}(1+1/x), delta=ln(2/F(C))>0, for each fixed H, liminf_i sum_{normal actual leaves l>H}1/(l-1)>=delta/2. No assumption Q->infinity in this assertion.

## 1. Universal summable exceptional set

Use Kevin Ford, Sieve Methods Lecture Notes, Spring 2023, Theorem 6.2, printed p.61 (https://ford126.web.illinois.edu/sieve2023.pdf), shift +1. For k=omega((p+1)/2)>=1 the count up to x is at most C1*x/(ln x)^2*(t(x)+C2)^(k-1)/(k-1)!, uniform in k. Both constants are absolute for this fixed shift. For odd p>3, d(p)=omega(oddpart(p+1)) is k or k-1. Thus j=k-1 is d or d-1. Define exceptional primes by d(p) outside the normal window, including the finitely many primes below a fixed sufficiently large cutoff.

For lower exceptions, b_- is increasing eventually; for p<=x, j<=b_-(x). Put t=t(x), u=2 sqrt(ln t/t), s=1-u in (0,1). For J=t(1-u), sum_{j<=J}(t+C2)^j/j! <= s^{-J} exp(s(t+C2)). Write I(s)=1-s+s ln s. Since I(1-u)>=u^2/2, the bound is O(exp(t)/t^2). Hence lower exceptional prime count up to x is O(x/(ln x*t^2)).

For upper exceptions in (X,2X], let x=2X and t=t(x). Since t(x)-t(X)=O(1/ln X) and b_+ has bounded derivative with respect to t eventually, j>=b_+(x)-2 for large X. Take s=1+u, u<=1/4 eventually. Sum for j>=b_+(x)-2 is at most s^{-(b_+(x)-2)} exp(s(t+C2)). Since I(1+u)>=u^2/(2(1+u))>=2u^2/5, this is O(exp(t)/t^{8/5}). The same count on the dyadic interval is O(X/(ln X*t^{8/5})). These inequalities follow by integrating I''(s)=1/s. Summing the reciprocal counts on dyadic intervals gives sum_{exceptional p>B}1/(p-1)=O((ln ln B)^(-3/5)), tending to zero. No probabilistic independence or conjectural prime estimate used.

## 2. Mixed leaf mass

Use prior mixed-leaf-frontier-20261210/PROOF.md, equation (1), with its pure-forest-gap-20261209/PROOF.md dependency:
sum_{mixed leaves}1/(l-1) >= 2^(-37)-17/[12(Q-1)].
That proof uses the source-free pure-forest gap, reachability from 2, disjoint upward paths, and the uniform repeated prime-power reciprocal tail. It is inherited paper proof with finite certificates, not rechecked here. Every mixed leaf l>=2Q-1. The exceptional reciprocal tail in section 1 vanishes, hence for all sufficiently large Q the error 17/[12(Q-1)] plus exceptional mass is <=2^(-38). This proves (a).

Every normal mixed l satisfies d(l)>=b_-(Q) by eventual monotonicity, and l+1>=2 Q^{d(l)}, so l-1>=Q^{d(l)} (d>=1). Each term in (a) is at most Q^{-b_-(Q)}, giving (b). The valuation at 2 gives sum over odd components of v_2(p^{f_p}+1)=a+1, hence L<=a+1. Taking logs proves the stated liminf since b_-(Q)/ln ln Q->1. Also, for each q in R the leaves with q|l+1 have distinct positive k=(l+1)/(2q). There are at most f_q such leaves, by the exact q-valuation balance, so their sum of 1/(l-1) is <=sum 1/(qk)<= (1+ln f_q)/q. Summing over q and applying (a) proves (c).

## 3. Finite persistent core strengthening

From any finite ordinary forest choose one downward child of each nonleaf, breaking the other edges. The resulting disjoint ascending paths start at actual leaves. If consecutive labels are s,r then r+1 is an even multiple of s, so r>=2s-1. A path from leaf l has total reciprocal sum <=2/(l-1) by geometric comparison of label minus one. Its portion above B has reciprocal sum <=2/(B-1), independently of its start. For exceptional leaves >B, the total tends uniformly to zero by section 1; for those <=B, the number is o(B), as follows directly from convergence of their reciprocal series (split at a fixed cutoff). Thus the above-B reciprocal contribution of all exceptional-leaf paths tends uniformly to zero. The same is true for paths from any fixed finite range l<=H. Repeated prime-power tail is uniformly O(B^{-1/2}): for q<=sqrt B there are <=sqrt B terms each <1/B, while q>sqrt B contributes <=sum q^{-2}. The binary component tail is <=1/B.

On a diagonal subsequence every finite set of components stabilizes. If the persistent core C is finite, F(C)<2 strictly: every member sufficiently far out contains C and an additional component, except possibly one member (distinctness). For fixed B above C, the log abundance contribution of components >B is exactly delta eventually. Subtract the uniformly vanishing contributions just bounded, using ln(1+1/x)<=1/x. The remaining paths start at normal leaves >H, each costing at most 2/(l-1). Therefore liminf_i sum_{normal leaves l>H}1/(l-1)>=delta/2 by letting B->infinity. This strengthens the previous fixed-J sparse support conclusion of local-mark-sparse-leaf-sieve-20261211/PROOF.md.

## Scope and checks

A: exact assigned parent Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and its R2.H1 (actual leaf bound), R2.H2 (internal exceptional count at fixed leaf bound) reviewed directly from current registered reduction files (parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8; R2 f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6). PR 169273 merged as reduction, not child proofs. Sibling R3.H1.R1 and top R1 and R1.H2.R1 definitions read. Both parities of e retained. With R={5}, d<=1 for every leaf, so the normal-window conclusion rules out finite persistent-core escape, already known by earlier fixed support. No new A bound or official node closed. Main progress B/C: no fixed support size and no fixed R. Full sibling proof/lease/agent-note inventory not verified; exact child web pages inaccessible, PR search returns many other branches. No Lean proof, official checker, or full recheck of inherited dependencies. Ford's published theorem is external. No measured 50/30/20 distribution; focus B/C due new analytic estimate. Check script is finite exact regression for arithmetic only, not a proof of analytic or forest claims. JS BigInt and independent Python Fraction/Sympy both returned [1261,999,296,1911] for path inequalities, support conversion, mass lower bound, and incidence, respectively. No synthetic test is a UPN witness.
