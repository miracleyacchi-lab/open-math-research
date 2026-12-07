# Focused extension: why diagonal freezing does not yet reach source-scale overlap

2026-12-07 JST. Follow-up to `deep_structural_attempt.md`; that frozen manuscript is unchanged.

**Finding.** Combining weighted Kruskal extraction, pointwise prime stabilization, the uniform tail estimate and the exact terminal abundance identities does not presently establish literal support inclusion, a fixed edit bound, or the source-scale overlap needed by the inherited rational-path arguments. The missing implication can be written exactly. This note proves what stabilization does give and identifies the additional rate assertion; it does not assert that actual H2 solutions violating that assertion exist.

## 1. The old loss becomes fixed; choosing a later partner does not shrink it

Suppose, hypothetically, that actual endpoints at fixed e have a_j→∞. Let D_j denote their binary forests. Pass to a diagonal subsequence with a pointwise limiting set D∞. The fixed phase is

\[
F(D_j)=\frac{T}{1+2^{-a_j}},\qquad T=5^X/2^Y.
\]

For a fixed j, define its nonpersistent part

\[
L_j=D_j\setminus D_\infty.
\]

Because D_j is finite, every one of its prime-membership indicators has stabilized by some common index N_j. Therefore

\[
\boxed{D_j\setminus D_k=L_j\quad(k\ge N_j).} \tag{1}
\]

In particular,

\[
\limsup_{k\to\infty}\bigl(F(D_j\setminus D_k)-1\bigr)
=F(L_j)-1. \tag{2}
\]

This is an eventual equality, not merely an estimate. After the limiting subsequence is fixed, taking the partner k farther out cannot improve the loss of that old endpoint j.

Pointwise convergence does imply

\[
\min L_j\longrightarrow\infty, \tag{3}
\]

where the minimum of the empty set is interpreted as infinity. For every fixed bound B, the memberships of all primes at most B eventually agree with the limit, so no such prime belongs to a late L_j.

It gives no comparison of this minimum with the moving exponent a_j.

## 2. The exact rate needed for a source-scale argument is stronger

Put ε_j=F(L_j)−1. If L_j is nonempty and p_j=min L_j, then

\[
\varepsilon_j\ge\frac1{p_j}.
\]

Thus any assertion of the form

\[
2^{a_j/2}\varepsilon_j\longrightarrow0
\]

necessarily implies

\[
\boxed{\frac{\min L_j}{2^{a_j/2}}\longrightarrow\infty} \tag{4}
\]

along the nonempty losses. Equation (3) does not imply (4).

The inherited uniform tail estimate gives a useful absolute bound. If every lost label exceeds 2^b, then

\[
\varepsilon_j
\le \exp\left(\frac{2b^2+6b+8}{2^b}\right)-1. \tag{5}
\]

It applies because L_j is a subset of the tail of the complete forest D_j, even though L_j itself need not be downward closed. For fixed b, late j satisfy its hypothesis. To use (5) at b comparable to a_j/2, however, one must first prove stabilization below that endpoint-dependent cutoff. The estimate supplies continuity in the cutoff, not this comparison between two growing parameters.

A simple abstract rate control is p_j any increasing sequence of odd primes and a_j=p_j. Then 1/p_j→0 but 2^(a_j/2)/p_j→∞. The singleton supports satisfy absolute reciprocal-tail decay and numerical label comparability, yet no subsequence repairs this rate. They are not complete ordinary forests and are not (E) endpoints; they demonstrate only that the topology and numerical-rate inference is invalid without additional arithmetic input.

## 3. The exact source identities control a ratio of gain and loss

For two actual fixed-phase endpoints with a_k>a_j, let

\[
I=D_j\cap D_k,\quad U=D_j\setminus D_k,
\quad V=D_k\setminus D_j.
\]

Canceling F(I) in the two exact identities gives

\[
\boxed{
\frac{F(V)}{F(U)}
=\frac{1+2^{-a_j}}{1+2^{-a_k}}.
} \tag{6}
\]

Equivalently,

\[
F(V)-F(U)
=F(U)\frac{2^{-a_j}-2^{-a_k}}{1+2^{-a_k}}. \tag{7}
\]

These equations control the net excess of the gain over the loss. They do not algebraically bound F(U)−1 or F(V)−1 by the source correction.

Indeed, for any positive rational η, the positive rational values

\[
u=1+\eta,\qquad
v=(1+\eta)\frac{1+2^{-a_j}}{1+2^{-a_k}}
\]

satisfy exactly the same ratio. The separate excess η can be much larger than 2^(−a_j/2). These scalar values are not asserted to be abundances of disjoint genuine-prime forests. Their role is to show exactly which inference cannot follow from (6) alone. A theorem exploiting the genuine prime factors and their complete successor rows would still be required to prohibit the corresponding cancellation.

Neither weighted embedding nor pointwise convergence provides a fixed number of factors in U and V. Applying a fixed-edit result at this point would insert its missing hypothesis. The same issue prevents reducing the difference to a single controlled prime ray: the extracted embedding may move prime labels and may introduce an unbounded collection of pure vertices, not one path with fixed arithmetic anchors.

## 4. Adding finitely many exact source congruences does not change the quantifiers

For a fixed finite set of ordinary primes B, one may also stabilize the source congruences. The values of 2^a modulo q² are periodic in a for each odd q∈B, so a finite common period permits an infinite subsequence on which all these source residues are constant. Together with dedicated Kruskal colors, this freezes both the selected prime labels and the corresponding finite source tests.

The resulting statement still has the form

\[
\forall\text{ fixed finite }B\quad\exists\text{ an extracted subsequence}.
\]

It does not make a previously chosen endpoint retain every one of its own primes or every source condition up to 2^(a_j/2). Refining a subsequence to freeze a new finite set may discard the endpoint whose loss one wanted to control.

There is one clear sufficient case. If infinitely many actual endpoints satisfy D_j⊆D∞, then each of these finite supports is contained in every sufficiently late endpoint, by pointwise stabilization. One can recursively select a literally nested subsequence. But a weighted Kruskal embedding does not establish that any whole endpoint is contained in D∞. Its charge-preserving matches may still change prime labels.

## 5. Conclusion of the extension attempt

The attempted bridge stops at the following unproved assertion: some extracted actual family must have its nonpersistent primes at source-scale distance, or must satisfy another arithmetic restriction strong enough to replace that rate. Fixed-cutoff stabilization, absolute tail convergence, and the exact net source ratio do not establish this assertion.

The analysis leaves open the possibility that the full prime-by-prime source equations could force it by a different argument. No counterexample among actual exact endpoints is claimed. The focused extension supplies no general finiteness proof and no new H2 reduction beyond the explicitly derived statements (1)–(7).
