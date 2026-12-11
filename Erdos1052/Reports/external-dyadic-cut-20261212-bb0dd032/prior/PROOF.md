# Erdős 1052 — two-scale incidence sieve and exponential rich-hub multiplicity

Date: 2026-12-12 JST. Status: paper-level proof; no Lean build, kernel check, official submission, or node closure. The new quantitative theorem is a consequence of the previously recorded mixed-leaf mass lower bound and the classical unconditional upper-bound sieve. The inherited pure-forest separation certificate was not independently rerun during this turn. No worldwide novelty claim. The original H2 remains open.

## 1. Exact definitions and scope

For a unitary perfect integer n, write n=prod_p p^{f_p}, with f_p=0 for absent primes. The exact identity is prod_{p|n}(p^{f_p}+1)=2n. Let P={p odd prime:f_p=1}, R={q odd prime:f_q>=2}. For p in P, its ordinary children are the q in P dividing p+1. An actual leaf has no ordinary children. All odd prime factors of a leaf successor lie in R, by the exact identity. A mixed leaf has at least one such odd factor. For q odd, let m_q count distinct actual leaves p with q|p+1. The valuation identity gives m_q<=f_q (and m_q=0 for q outside R). In particular no multiplicity or assignment of one leaf to only one hub is assumed.

For real D>=0 define H_D={q in R:m_q>q^D}, C_D=sum_{q in H_D}1/q, N_D=|H_D|. All sets refer to one actual n. The main result below does not assume a bound on the cardinality of R, the exponents, the number of leaves, or the sizes of source components.

## 2. General two-scale tail lemma (independent of the inherited gap)

Let B>=81 and S be any subset of actual leaves p>B such that no odd prime q<=B divides p+1 for any p in S. Then for an absolute constant K,

    sum_{p in S} 1/(p-1) <= K[(1+log(D+1)+C_D)/log B + B^{-1/2}].       (T)

All logarithms are natural unless marked log_2. The constant is independent of n,B,D and S.

Proof. For X>=B, write z=X^{1/4}. For 3<=y<=z, let H be any set of allowed odd primes <=y. Sieve integers in (X,2X] by forbidden residue 0 at every prime <=z, and by residue -1 at odd primes <=y outside H. The local forbidden-residue count rho(l) is 1 or 2; at 2 it is 1. Thus rho(l)/l <= min(2/l,2/3). CRT yields multiplicative rho(d) for squarefree d and a remainder bounded in absolute value by rho(d) (taking the exact number of integers in the interval). Since rho(d)<=d, the remainder sum for d<=z is O(z^2)=O(sqrt X). Ford, Sieve Methods Lecture Notes, Theorem 2.4, p.18, condition (Omega0), gives an absolute-constant upper bound O(X V(z)+sqrt X). The density factor is exactly

    V(z)=prod_{l<=z}(1-1/l) * prod_{3<=l<=y, l notin H}(1-1/(l-1)).

Mertens' estimates bound the full products by O(1/log z) and O(1/log y). Restoring H multiplies by prod_{l in H}(1+1/(l-2))<=exp(sum_{l in H}1/l+1), using log(1+1/(l-2))<=1/l+2/(l(l-2)) and sum over odd integers >=3 of 2/(l(l-2))=1. Therefore the number surviving is

    O(X exp(sum_H 1/l)/(log X log y)+sqrt X).                      (S)

First bound: take y=min(z,B), H empty. Every p in S in (X,2X] survives, since p>X>z and no odd q<=B divides its successor. As log y >=(1/4)log B, and 1/(p-1)<=2/X, the shell contribution is at most an absolute constant times

    1/(log X log B)+X^{-1/2}.                                      (A)

Second bound: take y=X^{1/(4(D+1))} whenever log X>=4(D+1)log 3, H=H_D intersect [3,y]. Discard p in S whose successor has an odd factor q<=y outside H. The number discarded is at most sum_{q<=y, q notin H_D} m_q <= y^{D+1}=X^{1/4}. The inequality follows from m_q<=q^D for q outside H_D, including m_q=0 outside R; overcounting a leaf is harmless. All remaining p survive (S). The shell contribution of all p in S is therefore at most an absolute constant times

    (D+1)exp(C_D)/(log X)^2 + X^{-1/2}.                            (B)

Combine rather than summing either estimate alone. Set A=(D+1)exp(C_D)>=1, b=log_2 B, k=ceil(log_2 A), X_j=B*2^j and t_j=b+j. Then 2^k b>=A b. Apply (A) when t_j<2^k b and (B) when t_j>=2^k b. The latter condition ensures log X_j>=A log B>=4(D+1)log 3, since B>=81. Up to fixed powers of log 2, the main terms are 1/(b t_j) and A/t_j^2. Split the first range into k blocks [2^i b,2^{i+1}b), i=0,...,k-1. Each block has at most 2^i b+1 terms, with each reciprocal <=1/(2^i b), so its contribution is <=2/b. For the second range, the decreasing-series integral comparison gives sum_{t_j>=2^k b} A/t_j^2 <= A[(2^k b)^(-2)+(2^k b)^(-1)]<=2/b. The error terms sum to O(B^{-1/2}). Since k<=1+(log(D+1)+C_D)/log 2, (T) follows. This proof includes D=0, H_D empty, and the boundary k=0. QED.

A useful cutoff formulation: if S has mass at least eta>0, then C_D+log(D+1)+1 >= (eta/K)log B-O(log B/sqrt B). Thus any fixed positive mass of leaves avoiding small hubs demands large total high-incidence harmonic mass. The conclusion is not a bound for arbitrary leaves that do use small hubs.

## 3. Application to the minimum repeated odd base (uses a previously proved gap)

Assume R is nonempty and Q=min R. The inherited result in `Erdos1052/Reports/mixed-leaf-frontier-20261210/PROOF.md` (blob 777beb24e0e503619e92535ff4bb217a642742bb) is

    sum_{mixed leaves p}1/(p-1) >= 2^(-37) - 17/[12(Q-1)].          (G)

Its dependency is the all-size pure-forest separation certificate `Erdos1052/Reports/pure-forest-gap-20261209/PROOF.md` (blob c049d1b9fae007c70540037434c56000568e2a82). Both the result and the provenance are given in the freshly read `variable-residue-incidence-sieve-20261212/PROOF.md` (blob dd7b6ae78a0b993bc222c62c1a77dbd0a428e27c). We use (G) as an established paper-level research lemma, not as a newly verified computational or Lean result. The two-scale lemma (T) is independent of it.

For sufficiently large Q the right side of (G) is at least eta=2^(-38). Every mixed leaf p is >=2Q-1 and its odd successor factors are all >=Q. Apply (T) with B=Q-1 and S equal to all mixed leaves. There are absolute kappa>0 and Q0 such that for all Q>=Q0 and all D>=0,

    C_D + log(D+1) + 1 >= kappa log Q.                            (H)

Uniformity in D matters: the cutoff was chosen after D in (T), while K was not. Taking D=0 and using H_0 subset R yields sum_{q in R}1/q >= kappa log Q-1. This is much stronger than a merely divergent reciprocal sum.

Choose 0<c<min(kappa/8,1/8) and D=Q^c. Since log(D+1)<=c log Q+log 2, (H) gives C_D >=(kappa/2)log Q for sufficiently large Q. Put N=N_D and Y=Q+N. All H_D primes are >=Q, and the sum from those >Y is <=N/Y<=1. Uniform prime reciprocal Mertens estimates give an absolute C0 with

    C_D <= sum_{Q<=q<=Y, q prime}1/q +1
        <= log log(Q+N)-log log Q+C0.

Consequently log(Q+N) >= exp(-C0) Q^(kappa/2) log Q. Since c<kappa/2, this implies for large Q

    N_D >= exp(Q^c).                                               (E)

Therefore there exist absolute c>0,Q0 such that every UPN with Q>=Q0 has at least exp(Q^c) DISTINCT odd primes q satisfying m_q>q^{Q^c}, hence f_q>q^{Q^c}. The same c is used in the count and incidence threshold. It also follows that |R|>=exp(Q^c) and a+1>=max m_q because each distinct odd component contributes at least one factor of 2 to the exact identity. No explicit numerical c or Q0 is extracted. In particular any family with |R|<=exp(Q^{o(1)}) cannot have Q tending to infinity (equivalently, along Q->infty, log log(max(3,|R|))/log Q must have positive liminf).

This result restricts the escaping minimum-base regime of the original problem. It does not exclude all such regimes; |R| and f_q may both grow sufficiently fast. In the exact assigned single-five H2, Q=5, so (E) has no application. It does NOT prove a uniform leaf bound or an internal-exception bound there. Neither the original H2, its R2 children, nor Erdős 1052 is closed.

## 4. Provenance / comparison

- Subbarao–Warren (1966), *Unitary Perfect Numbers*, Canadian Mathematical Bulletin 9, 147–153, Theorem 4 (fixed component count). https://doi.org/10.4153/CMB-1966-018-4
- Graham (1989), *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27, 317–322. https://www.fq.math.ca/Scanned/27-5/graham.pdf
- Ford, *Sieve Methods Lecture Notes*, Theorem 2.4, p.18. https://ford126.web.illinois.edu/sieve2023.pdf (primary theorem text and page image inspected).
- Latest research predecessor: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/variable-residue-incidence-sieve-20261212/PROOF.md (separate two-residue sieve and lower bound a+1>=exp(Q^c)). It did not state the combined rich-hub theorem above. Compare also `ordinary-edge-tightness-20261212`, `normal-leaf-support-20261211`, and `local-leaf-incidence-sieve-20261211`.
- Shared ledger freshly read at blob 1fcb7f698ae7d2cbba1782bcf3420c2ce7ef19b7; workflow c8eec8f1bd98c0589df86fc8a17728f7ad53be0e; verification fee1ace03945d460fdcefe86e70a28de4395f539. Targeted comparison with previous research, not exhaustive archive review.
- Exact merged official reduction `reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean` blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6, PR #169273 merged. Both children retain both e parities, e>=41, 8 not dividing e, and all literal filters. PR #42923 merged. The official repository returned HTTP 429 on further targeted reads; full current tree/lease/other proofs were not exhausted. Per research workflow no automatic retry or fallback mutation; local resumable report only.

## 5. Verification scope

`check.py` provides finite exact-arithmetic regressions for the dyadic split, the incidence-discard inequality, and the classical five UPN valuation identities. These do not verify the analytic sieve, Mertens' theorem, inherited (G), or an arbitrary UPN classification. No Lean source added. The central argument is the paper proof in sections 2–3.
