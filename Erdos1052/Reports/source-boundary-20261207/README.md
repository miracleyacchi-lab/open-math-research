# Source-scale loss and retained boundary mass — continuation of Erdős 1052

**Date: 2026-12-07 JST. Status: mathematical derivations and exact finite controls; original H2 and Erdős #1052 remain open.**

This report continues the research recorded at main `ebd5421a47a724ae046024115785a43621d8e9f3`, ledger blob `ccfc3be3f9ce3f6df5a79f3653d29e5f3f549db6`. The current turn read the entire 34,898-character ledger addition since the preceding completion audit, the six new primary proofs, and the older primary results identified in the accompanying manifests. It is a targeted continuity audit, not a claim to have re-proved every archived result or to have established literature priority.

Before publication, main had advanced to `0d67c2a89b488c74ead2279fb6157b3923f30199`, ledger blob `3ed325e1ce74a2b85d71c751da4710b8bcb0abc0`. The additional 6,012-character ledger suffix and both `nested-band-packing-20261207` primary manuscripts were checked. They give packing and bounded-edit growth restrictions under inclusion; they do not assert the boundary-mass conclusion below or close arbitrary incomparable supports. Their existing results are retained and not counted as discoveries of this turn.

The exact target is

`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

Its archived declaration is unchanged in this report; see `TARGET_H2.txt`, Git blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`. In particular it includes even five-exponents, requires `e >= 41`, and imposes `e % 6 = 1` only when e is odd. This is a branch of the original finiteness question, not the whole question.

## 1. Definitions and exact scope

For a positive unitary-perfect integer in the target branch, write

\[
N=2^a5^e\prod_{p\in P}p,
\qquad
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Here a and e are positive integers and P is a finite set of distinct primes outside `{2,5}`. An ordinary prime means a prime outside that set. Unique ordinary-prime supply gives the complete, disjoint source forests D2 and D5. A row is

\[
p+1=2^{h_p}5^{w_p}\prod_{q\in\operatorname{Ch}(p)}q.
\]

Children strictly decrease, every ordinary factor occurs to exponent one, and no ordinary child has two suppliers. Define

\[
F(S)=\prod_{p\in S}(1+1/p),\quad
H(S)=\sum_{p\in S}h_p,\quad W(S)=\sum_{p\in S}w_p,
\]

\[
c=v_5(2^a+1),\quad X=c+W(D_2),\quad Y=H(D_5).
\]

The inherited source identities are

\[
Y=\lfloor X\log_2 5\rfloor,\quad
(1+2^{-a})F(D_2)=5^X/2^Y,\quad
(1+5^{-e})F(D_5)=2^{Y+1}/5^X.
\]

The preceding completion audit proves c <= 1 for every positive exact balance (E), using the all-e exclusion of ordinary prime 41. That result is a dependency of section 5 below, not a new result of this turn.

### Source-only admissibility used for the main theorem

The theorem in sections 2–4 needs less than (E). Fix beta in `{2,5}`, gamma the other prime, n >= 1, and Q = beta^n + 1. Assume the ordinary part of Q is squarefree and that its ordinary prime factors generate a complete, collision-free finite forest D by factoring every p+1. Every row has the form

\[
p+1=\beta^{b_p}\gamma^{d_p}
\prod_{q\in\operatorname{Ch}(p)}q,
\]

with its smooth coefficient an even integer at least two. For beta=5 the own exponent b_p may be zero. These assumptions imply that all vertices are <= Q and every antichain has product <= Q. They follow from (E). We do not require H(D) <= n, F(D) < 2, a bounded total cross-charge, or c <= 1 for the source-only theorem.

Let U be a nonempty ancestor-closed subset of D: if a child belongs to U, its ordinary parent also belongs to U. Equivalently D minus U remains downward closed. Write

\[
E_U=F(U)-1>0,
\quad
\Pi_U=\prod_{\substack{q\in D\setminus U\\
\operatorname{parent}(q)\in U}}q. \tag{1}
\]

The empty boundary product is one. The product Pi_U consists of the roots exposed when U is removed. It is not the product of the disappearing labels. For comparison with another actual balance, U = D_beta minus P' is ancestor closed, so (1) applies without support inclusion.

## 2. Boundary-mass theorem

**Theorem (paper proof, using Grieve–Wang).** Consider any sequence of admissible source forests with fixed beta, n_j tending to infinity, and nonempty ancestor-closed U_j. If

\[
\log\left(1+\beta^{n_j}(F(U_j)-1)\right)=o(n_j), \tag{2}
\]

then

\[
\boxed{\log\Pi_{U_j}=n_j\log\beta+o(n_j).} \tag{3}
\]

Thus deletion whose abundance loss has size at most beta^{-n+o(n)} exposes boundary roots with almost the full logarithmic size of the source. Neither the number of roots, leaves, branches, or vertices nor their labels is bounded in the hypotheses.

The proof also gives

\[
H(U_j)\log2+W(U_j)\log5=o(n_j),\qquad |U_j|=o(n_j),
\]

where H and W always denote the ordinary row valuations at 2 and 5, respectively. These are conclusions about the deleted part, not assumptions bounding the size of the whole forest.

An equivalent uniform consequence is: for every fixed delta in (0,1), there exist epsilon_delta in (0,1/2) and N_delta such that, for every admissible source with n >= N_delta and every nonempty ancestor-closed U,

\[
F(U)-1\le\beta^{-(1-\varepsilon_\delta)n}
\quad\Longrightarrow\quad
\Pi_U\ge\beta^{(1-\delta)n}. \tag{4}
\]

The constants are not supplied effectively. A maximum/minimum over the two bases gives one choice valid for both beta=2 and beta=5. Formula (4) is not a uniform bound on n, a, e or X.

### Proof

Set m = n log beta and A = 1 + beta^n E_U. For every p in U, E_U >= 1/p. Assumption (2) therefore gives

\[
\exp(m-o(m))\le p\le Q=\exp(m)+1. \tag{5}
\]

The product of two incomparable vertices is at most Q, whereas (5) would make it \exp(2m-o(m)). Hence, eventually, all vertices of U lie on one path. Ancestor closure makes it a whole path from one true source root r to a bottom vertex p_1. All children of p_1 are retained.

List the path from bottom to top as p_1,...,p_s=r. Put

\[
p_1+1=M_1B,\quad M_1=\beta^h\gamma^w,
\quad B=\prod_{q\in\operatorname{Ch}(p_1)}q,
\]

and write p_i+1 = m_i p_{i-1} for i >= 2. The integer m_i >= 2 includes the smooth row factor and the retained side-child product. Define G=1, D=1 initially; at each higher row replace

\[
(G,D)\longmapsto(m_iG,m_iD+1).
\]

Then

\[
r=G M_1 B-D,\qquad 1\le D\le2G-1,\qquad
r-1\ge G(p_1-1). \tag{6}
\]

Since p_1 >= \exp(m-o(m)) and r <= Q, (6) implies log G=o(m). Let C=Q/r, an integer because r is a source root. Also log C=o(m). Consequently

\[
R=1+CD\ge2,\quad \log R=o(m),\qquad
CGM_1B=\beta^n+R. \tag{7}
\]

The own-base factor beta^h divides the right side of (7). Eventually 0<R<beta^n, so

\[
h\le v_\beta(\beta^n+R)=v_\beta(R)
\le\log_\beta R=o(n). \tag{8}
\]

We next show w log gamma=o(m). Otherwise a subsequence has w log gamma >= eta m for a fixed eta>0. On the other hand gamma^w <= p_1+1 <= Q+1, so its logarithm is O(m). Apply Grieve–Wang, Theorem 1.2, over the rationals with S={infinity,beta,gamma}, to the S-unit arguments

\[
(x,y)=(\beta^n,\gamma^w),
\qquad f_j(x,y)=x+R_j,\quad g_j(x,y)=y. \tag{9}
\]

The two polynomial degrees are fixed and positive, the polynomials are coprime, f_j has a nonzero constant term, and their coefficient heights are o(m). Both coordinate heights are of order m. The theorem uses the full logarithmic gcd, including primes in S. Since gamma^w divides beta^n+R by (7), the gcd in (9) is gamma^w, of logarithm at least eta m. This excludes the small-gcd alternative after choosing its error parameter sufficiently small.

The exceptional alternative also cannot occur. A fixed nonzero character (u,v) on the two-dimensional torus would have height

\[
h(\beta^{un}\gamma^{vw})
\ge\max(|u|n\log\beta,|v|w\log\gamma), \tag{10}
\]

which is bounded below by a positive multiple of m. This follows from the distinct prime valuations, including when either exponent is negative. It contradicts the small-height translate asserted by the exception. The finite union of subgroups is handled by passing to an infinite subsequence in one member. Thus w log gamma=o(m).

Equations (8)–(10) prove log M_1=o(m). Now (5) gives

\[
\log B=\log(p_1+1)-\log M_1=m+o(m). \tag{11}
\]

The full exposed boundary consists of B and the side-child products on the higher path rows. Their additional product is at most G. Therefore

\[
B\le\Pi_U\le BG,
\]

and (3) follows. In particular the asymptotic hypotheses exclude an empty boundary. For (4), if no epsilon,N existed for a fixed delta, choose counterexamples with epsilon tending to zero and n tending to infinity. These satisfy (2), while their boundary logarithms stay at most (1-delta)m, contradicting (3). This proves the uniform formulation.

Finally, write each upper multiplier as m_i=s_i B_i, with s_i its 2/5-smooth factor and B_i its retained side-child product. The product of all deleted smooth row factors is at most M_1 G, whose logarithm is o(m). Each deleted row contributes a factor at least two, so the number of deleted rows is o(n) as well.

## 3. What the theorem changes, and what it does not

The earlier leaf-retention argument treats the weaker square-root scale. It yields lower bounds for a lost bottom's retained child product, but does not itself give the full source logarithmic mass in (3). The present result combines the old affine/cut identities with the moving-gcd step of the recent minimum-source paper. It is an integrated extension to a precisely defined boundary product, not a claim of an unrelated new mechanism or literature priority.

For a sequence of pairs of actual balances with a selected old source exponent n tending to infinity, let U=P minus P' and let Pi be the product of all retained ordinary primes whose old parent belongs to U. If

\[
\log(1+\beta^n(F(U)-1))=o(n),\qquad \log\Pi=o(n),
\]

then eventually no vertex of the old beta-source is lost. Indeed apply the theorem to U intersect D_beta; its loss is no larger and its boundary product divides Pi. This gives a checkable sufficient condition for retaining a whole old colour. It does not establish either of those estimates for arbitrary H2 pairs, nor does it require the retained vertices to keep their colour in the new solution.

There is also a condition implying actual uncoloured containment. Put

\[
M=\max(a\log2,e\log5),\qquad M\longrightarrow\infty.
\]

If

\[
\log(1+\exp(M)(F(U)-1))+\log\Pi=o(M), \tag{C}
\]

then P is a subset of P' eventually. To prove this, a lost label would be at least exp(M-o(M)). The old source containing it must therefore have logarithmic size s=M+o(M), since every label of that source is at most exp(s)+1 and s<=M. Its nonempty deletion meets (2) but has boundary product with logarithm o(s), contrary to (3). This implication does not require the two old source sizes to be comparable. It supplies an explicit additional hypothesis under which existing inclusion theorems can be used; it does not prove (12a) for arbitrary pairs.

The scale restriction matters. A square-root condition such as beta^{n/2}(F(U)-1) tending to zero does not imply (2). Nor does small abundance loss imply a small boundary product: the theorem says that, in its regime, a nonempty deletion forces that boundary product to be large. Removing genuine support inclusion from the minimum-source proof therefore still needs a real boundary estimate.

In the exact-E setting, the related conclusion that every leaf is at most beta^{(1-epsilon)n} for some fixed positive epsilon at sufficiently large n already follows from the older joint-charge-elimination theorem. That older theorem was stated with exact-E hypotheses; we do not silently extend its scope to all source-only admissible forests. The leaf consequence is not counted as a new result here.

## 4. Why skew source scales remain open

The comparable-scale use of Grieve–Wang in (9) is valid. It does not prove the stronger estimate

\[
\log\gcd(\beta^n+R,\gamma^t+1)=o(n)
\]

when t/n tends to infinity. In that regime the theorem's height scale is t log gamma. The character (1,0) already has height n log beta=o(t), so the small-height exceptional alternative is allowed. A bound measured against the larger height would also be insufficient for a conclusion on the smaller scale. This is a concrete failure of the proposed extension, not a defect in the published theorem.

The new boundary theorem avoids this problem: the cross exponent w in the *single bottom row* always satisfies gamma^w <= p_1+1 <= beta^n+2. If it is not sublinear, it is automatically comparable to n. The opposite whole-source exponent t has no such bound.

## 5. A separate exact H2 corollary: e cannot decrease under inclusion

**Corollary.** Suppose both (a,e,P) and (a',e',P') satisfy the exact H2 assumptions, and P is a subset of P'. Then

\[
\boxed{a'\ge a,\qquad e'\ge e.} \tag{12}
\]

If the inclusion is proper, a'>a. This does not assert that all H2 supports are comparable.

**Proof.** Whole-balance valuations give a=H(P) and e=c+W(P). Thus

\[
a'-a=H(P'\setminus P),\qquad
e'-e=W(P'\setminus P)+c'-c.
\]

The inherited all-e bound c,c' in {0,1} gives e'-e >= -1. If a decrease occurs, necessarily

\[
e'=e-1,\quad c=1,\quad c'=0,\quad W(P'\setminus P)=0. \tag{13}
\]

For an exact balance, odd e forces c=1: the five source supplies ordinary prime 3; the binary source and its ordinary roots cannot supply it again. Consequently a is even, every binary ordinary root is 1 modulo 3, and

\[
1\equiv\frac{2^a+1}{5^c}\equiv2(-1)^c\pmod3.
\]

Thus c is odd and hence equals one. Applied to (13), c'=0 implies e' is even, so e is odd. The H2 odd-exponent condition gives e=1 modulo 6 and hence 3 divides e'.

But no H2 exponent is divisible by 3. For odd exponents this follows from the same modulo-6 condition. For even exponents, 8 not dividing e' leaves 2-adic order one or two. If 3 divides e', these cases respectively give e'=6 modulo 12 or e'=12 modulo 24, prohibited by the literal H2 filters d=6 and d=12. This contradiction proves (12). Every ordinary row has h_p >= 1, so proper inclusion gives a'>a.

This strengthens the previous general-E estimate e'-e >= -1 specifically on the exact H2 class. It uses the preceding all-e c<=1 theorem and only part of the literal H2 filters. It is not a new universal monotonicity theorem for all exact balances.

## 6. Fixed-X branch and the remaining obstruction

The existing charged-prefix theorem bounds e in terms of X. An alleged infinite bounded-X family can therefore be thinned to fixed X,e,Y,D5. Then the two-source comparison phase is exactly fixed, not merely convergent. In the recent switch-corrected comparison, both switched sets are empty and its normalized phase Q equals one. A result assuming nonzero transfer difference cannot be used on this branch. The recent minimum-source theorem also requires e' different from e and min(a log 2,e log 5) tending to infinity, both of which fail after this thinning.

The new odd-a direct-root-charge result does close bounded-X divergence if all charged labels stabilize, and closes nested odd-a divergence. It does not close arbitrary charge escape or the even-a branch. The accompanying bounded-X audit states the exact source-root consumption identities and the pure-frontier recurrence; these are necessary conditions, not a proof that all supports have a nested subsequence.

The outstanding alternatives include:

- bounded X with positive residual charge and escaping charged roots or source ancestors, in particular incomparable supports and the even-a branch;
- unbounded X without the required quantitative overlap estimates;
- skew, large two-way source-root exchange, and nested families with large exponent jumps;
- the other branches of the original Erdős problem outside this H2 target.

No absolute A with a <= A for all H2 candidates has been obtained.

## 7. Verification and provenance

`new_boundary_check.py` checks the complete source forests of the genuine exact balances (a,e)=(2,1),(6,1),(18,4), corresponding to N=60,87360,146361946186458562560000. All are outside H2 because e<41. It exhausts their 48 ancestor-closed cuts (42 nonempty), verifies the exact boundary-product telescope, checks all 14 one-path cuts and six small-loss path cases, and checks the affine identities on 3,906 integer multiplier words. The synthetic words make no primality or solution claim. All checks pass. Re-running produced the same JSON. These finite identities support the implementation; they do not verify the asymptotic use of Grieve–Wang computationally.

The separate continuity script checks the residue implications used in section 5 and elementary charge cases. The main new analytic theorem has not been formalized or kernel-checked. No Lean helper count is presented as progress on H2. There was no official submission, new pull request, role or lease change.

### Primary references

1. N. Grieve and J. T.-Y. Wang, *Greatest common divisors with moving targets and consequences for linear recurrence sequences*, Transactions of the AMS 373 (2020), 8095–8126, DOI [10.1090/tran/8220](https://doi.org/10.1090/tran/8220). The [arXiv v2 PDF](https://arxiv.org/pdf/1902.09109), marked 10 August 2021, was read directly: Theorem 1.2 and the full gcd definition on printed p.2; heights on p.7; fixed-character interpretation in section 3. Main external input to section 2.
2. Same research repository, `Reports/minimum-source-step-20261207/PROOF.md`, blob `4056e28ae6d5eace9b61b936004694cd539ffeb2`: affine path and moving-gcd mechanism, with its exact containment/comparability qualifications.
3. `Reports/cut-residual-order-20261206/PROOF.md`, blob `32ca7a695a2a1f0472d298fcc6ad657d18bf46f0`: prior cut identities and root-mass comparison. The boundary-mass result above is an integration with the newer smooth-factor argument.
4. `Reports/leaf-retention-20261207/PROOF.md`, blob `733adf96dd25a25f38c630ac31d9194cddb0b665`: square-scale leaf persistence and retained-child estimates; its hypotheses are not silently strengthened.
5. `Reports/joint-charge-elimination-20261205/PROOF.md`, blob `9461db07137f07b5d93248f96fab2351f4b233a0`: previous marked-charge theorem, already implying a relative leaf-size gap.
6. `Reports/completion-audit-20261207/GLOBAL_41_COROLLARY.md`, blob `9b00d4ca1e86c4c9a71f7ea67e71c291bd06cc15`: all-positive-E exclusion of 41 and c<=1, used in section 5.
7. The accompanying continuity and bounded-X manifests identify the direct-root, joint-phase, switch-corrected, source-core and exact-target originals individually. No result is attributed to a whole repository without its primary file.

Public status was rechecked in [Formal Conjectures, Erdős 1052](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean): the finiteness theorem remains marked research open. The problem-page direct fetch and the Hargrave v2 Zenodo endpoint were unavailable this turn; no claim of exhaustive live version coverage is made. Earlier literature audits remain recorded, without being recounted as newly verified primary-source work.
