# Erdős 1052 — external charge, simultaneous cut capacity, and dyadic-depth escape
2026-12-12 JST. Paper-level; no Lean/kernel/official checker or node closure. No global novelty claim.

## 1. Scope and inputs
Let n be unitary perfect, so prod(p^f+1)=2n. Let a=v_2(n), P be odd primes of exponent one, R be odd primes of exponent at least two, H={2} union R, Q=min R when R is nonempty. The unique ordinary-prime suppliers define finite disjoint forests D_s, s in H, rooted at the odd ordinary factors of s^f_s+1. Indeed an ordinary-to-ordinary edge strictly decreases downward, and each ordinary prime has exactly one supplier with valuation one. G_s={s} union D_s denotes the group of prime bases (not prime powers). L denotes ordinary leaves, and m_q counts distinct leaves p with q|p+1. All ordinary leaf odd factors lie in R.

Inherited paper result, from the immediately previous two-scale incidence proof (`erdos1052_rich_hub_20261212/PROOF.md`, equations (T),(H)): for some absolute kappa>0,Q0, for every real D>=0 and every UPN with Q>=Q0,
 C_D+log(D+1)+1 >= kappa log Q, C_D=sum_{q in R:m_q>q^D}1/q. (H)
This depends on the earlier mixed-leaf lower bound and its pure-forest gap certificate, not independently rerun here. The following charge and cut lemmas and screen estimate are independent of (H).

## 2. External charge and cut theorem (elementary)
For s,r in H let c[r,s]=sum_{p in G_s}v_r(p^f_p+1). Cancelling ordinary factors gives
 T_s=prod_{p in G_s}(1+1/p^f_p)=prod_{r in H}r^c[r,s]/s^f_s.
All T_s>1 and prod T_s=2. For odd q in R put x_q=sum_{s!=q}c[q,s], y_q=c[2,q], U_q=prod_{r in H except 2,q}r^c[r,q]. Then T_q=2^y_q U_q/q^x_q, and 1<T_q<2, hence x_q>=1 and y_q<1+x_q log_2 q. Divide m_q into leaves owned by q and other leaves. The former count is at most y_q, the latter at most x_q by exact valuation counting. Therefore
 m_q < 1+x_q(1+log_2 q). (E)
This bridges total leaf incidence to actual external charge without any upper bound on self-return or number of groups.

More generally, for any nonempty S subset R define G(S)=union_{s in S}G_s, b_r(S)=sum_{s outside S}c[r,s] for r in S, B_S=sum b_r, Y_S=sum_{s in S}c[2,s], and W_S=sum_{r in S}b_r floor(log_2 r). Let M_S be the number of distinct leaves (any owner) with at least one prime factor of p+1 in S. No double counting of a leaf that hits many r in S. Cancel ordinary factors and internal hub transfers in prod_{s in S}T_s to obtain
 T_S=2^Y_S U_S / prod_{r in S}r^b_r, U_S=prod_{s in S, r in R outside S}r^c[r,s].
Because 2 is outside S, 1<T_S<2. Hence Y_S<1+sum b_r log_2 r. Inside leaves counted by M_S are <=Y_S; outside leaves counted by M_S are <=B_S. Thus
 M_S < 1+sum b_r(1+log_2 r) <= 1+3W_S. (C)
The final inequality uses floor(log_2 r)>=1, 1+log_2 r<floor(log_2 r)+2<=3floor(log_2 r). For S=R the only outside owner is 2. Therefore all mixed leaves require actual binary-forest outgoing charge of total weighted size W_R>(M_R-1)/3. For R={5} this specializes to the existing two-source structure, not an absolute cap on leaves or exceptions.

Simultaneous version: suppose J distinct odd hubs q have m_q>=Jt for an integer t>=2. Greedily assign t distinct leaves to each q, no shared leaf assignments: before assigning a q at most (J-1)t leaves were used. Directed hub network s->r (r odd, r!=s) has integral capacity c[r,s] floor(log_2 r). For every S subset R with j of the chosen hubs, M_S>=jt. By (C), W_S>(jt-1)/3>=jt/6 if j>=1. Connect each chosen q to a terminal with capacity d=floor(t/6). Every cut separating 2 and the terminal has capacity at least Jd: if S is the odd hubs on the terminal side, incoming capacity is W_S and arcs to terminal from chosen hubs outside S have capacity (J-j)d. For S empty this is immediate. Max-flow min-cut yields an integral flow from 2 delivering d to every chosen hub simultaneously. This is a routing certificate in weighted charge units, not a claim of literal indivisible prime powers physically travelling along paths. In particular using (H) and the later count result, one can choose J=ceil(exp(Q^c)), t=floor(Q^(Q^(2c))/J), so t tends rapidly to infinity and every terminal has m_q>=Jt. This excludes attempts to sustain high incidence by isolated internal cycles; it does not bound the available capacities or a.

## 3. Quantitative dyadic screen (independent of H)
Fix k>=0 and a real delta in (0,1). Assume Q sufficiently large. Set Y=Q^delta and M=prod_{3<=ell<=Y, ell prime}ell. For r=0,...,k and prime ell=1 mod 2^(r+1), the set A_{ell,r} of residues of exact multiplicative order 2^(r+1) has size 2^r. When v2(f_q)=r and q mod ell belongs to A_{ell,r}, ell divides q^f_q+1. Since ell<Q, f_ell<=1. Across ALL r and q, each ell therefore witnesses at most one offending repeated hub. The exceptional hubs count <=Y and reciprocal mass <=Y/Q. All other repeated hubs with depth r lie in a union of reduced classes modulo M of density
 theta_r=prod_{ell<=Y, ell=1 mod 2^(r+1)}(1-2^r/(ell-1)).
Mertens in fixed arithmetic progressions gives sum_{ell<=Y, ell=1 mod 2^(r+1)}1/ell=(1/2^r)log log Y+O_r(1), hence theta_r<=C_r/log Y (zero factors also harmless). No uniformity as k grows is asserted.

For q<=M^2 with q>=Q, ordinary Mertens gives reciprocal mass <=delta log Q+O_delta(1). Indeed log M<=Y log Y, so log log M^2<=delta log Q+log log Q+O_delta(1); subtract log log Q, and if M^2<Q the sum is empty. For x>=M^2, Brun-Titchmarsh bounds primes in the allowed classes by 4 theta_r x/log x. Partial summation from M^2 to T>=M^2 gives reciprocal mass <=4 theta_r(1+log log T) for large Q. If T<M^2, this contribution is empty. Take T=a+3: the binary valuation identity gives number of odd prime-power components <=a+1, so the repeated hub reciprocal tail above T is <=1. Combining over r=0..k (count small prefix only once),
 C_low=sum_{q in R:v2(f_q)<=k}1/q <=delta log Q+O_delta(1)+C_{k,delta}(1+log log(a+3))/log Q. (S)
The bound is uniform in all exponents and hub counts, even when they are unbounded. Constants may depend on k and delta. Use of M growing with Q is valid because Brun-Titchmarsh is uniform in x>M, not a fixed-modulus asymptotic.

## 4. Main dichotomy and transfer amplification
Choose d>0 with d<min(kappa/8,1/8), D=Q^(2d), delta=min(kappa/16,1/4). By (H), rich H_D has reciprocal mass >=(kappa/2)log Q for large Q. By (E) every such q satisfies x_q>q^(Q^d) for large Q uniformly in q>=Q: (q^D-1)/(1+log_2 q)>=q^(Q^d) since D-Q^d>=1 and q sufficiently large. Thus high incidence implies large external, not only self, charge.

For each fixed k choose c_k>0 sufficiently small in (S), e.g. c_k=kappa/(16 max(1,C_{k,delta})). When log log(a+3)<=c_k(log Q)^2, (S) gives C_low<=(kappa/4)log Q for large Q. Consequently H_D intersect {q:v2(f_q)>=k+1} has reciprocal mass >=(kappa/4)log Q. If it has N elements, cut at Q+N: tail <=1 and ordinary Mertens gives mass <=log log(Q+N)-log log Q+O(1). Therefore log(Q+N)>=C Q^(kappa/4)log Q for absolute C>0, and N>=ceil(exp(Q^d)) eventually. Both the high-depth count and external-charge threshold hold with the same absolute d. Moreover these q have m_q>q^(Q^(2d)), so section 2 gives simultaneous weighted routing from 2 to J=ceil(exp(Q^d)) of them with demand floor(floor(Q^(Q^(2d))/J)/6) each.

Thus for every fixed k, for sufficiently large Q either
 a+3>exp(exp(c_k(log Q)^2)),
or at least exp(Q^d) odd repeated hubs satisfy 2^(k+1)|f_q, x_q>q^(Q^d), m_q>q^(Q^(2d)).
If all odd repeated exponent depths are <=k, the first holds. This improves a>=exp(Q^c) in the bounded-depth class. Still no unrestricted upper bound, and for single-five H2 the large-Q premise is inapplicable. Both parities retained, neither R2.H1 nor R2.H2 closed. The cut identity applies even when Q is small. No percentage or priority claim.

## 5. Sources and verification
- Immediately previous turn: `erdos1052_rich_hub_20261212/PROOF.md` (two-scale incidence bound). Inherited mixed-leaf lower bound: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/mixed-leaf-frontier-20261210/PROOF.md ; pure-forest certificate https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/pure-forest-gap-20261209/PROOF.md . Not independently rerun here.
- Freshly read ledger blob 1fcb7f698ae7d2cbba1782bcf3420c2ce7ef19b7 and cross-hub-slack-20261211, local-harmonic-profile-dyadic-screen-20261211. Their transfer identity and order-class screen credited. Their fixed modulus screen does not by itself give (S); the growing modulus and uniform Brun-Titchmarsh bound are used here. This is targeted, not exhaustive, literature/competition review.
- Brun-Titchmarsh: https://encyclopediaofmath.org/wiki/Brun-Titchmarsh_theorem ; Montgomery–Vaughan form, Lemma 11.1, https://pure.mpg.de/rest/items/item_3185527_2/component/file_3276806/content . Fixed progression Mertens: https://link.springer.com/article/10.1007/s40993-025-00640-y section 1.3.
- Official reduction https://github.com/lefttosolve2/open-math-agents/pull/169273 , exact R2 blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 from preceding turn. Previous official reads encountered HTTP 429, not automatically retried. Public root https://www.erdosproblems.com/1052 remains open. Public working report https://erdosproblemaday.com/report/1052 describes a finite-box solver-dependent certificate, not a complete proof; not reproduced here.
- `check.py` ran twice identically, exact arithmetic: known UPNs 5, odd hubs 2, leaves 9, order classes 93, powers 74536, CRT counts 16, synthetic transfer groups 7821, incidence controls 31284, actual odd hub cuts 2. Cut ownership reconstructed downward in a separate check. Synthetic groups are not actual UPNs; finite checks do not establish the analytic estimates or (H). Lean not installed in local runtime. No official submission.
