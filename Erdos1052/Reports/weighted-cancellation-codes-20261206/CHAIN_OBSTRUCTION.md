# Arbitrary cut chains: verified special case and a cheap multi-branch return

2026-12-06 JST. Independent working note for the continuation after the linear-cancellation-mass report. The calculation below explains an obstruction to one proposed proof route. It does not refute a uniform support-count theorem for genuine exact-E sources, and it does not give an H2 counterexample.

## 1. Exact recurrence on every ancestor-cut chain

For a cut with remaining smooth mass V, root product R and reverse residual Delta=V-R, remove an available root p with

\[
p+1=M_p\prod_{q\text{ child}}q.
\]

Write C=R/p, the product of every other available root. The new values satisfy

\[
V'=V/M_p,\qquad R'=C(p+1)/M_p,
\qquad\boxed{\Delta'=(\Delta-C)/M_p.}
\]

For a modulus m|t, the dual residual identity gives m|g_A if and only if m|Delta_A. At such a support point, R is a unit modulo m because R is congruent to the 2,5-smooth unit V.

## 2. One advancing unary branch

Suppose an interval advances a single ordinary path, every processed row on it has just one ordinary child, and all other frontier roots remain fixed. Compose its rows to obtain

\[
p=Aq-D,\qquad A=\prod M_v,\qquad1\le D\le A-1.
\]

The fixed other-root product C is a unit modulo m. If both endpoint cuts are supported, the recurrence gives m|CD, hence m|D. Therefore A>m. This argument allows arbitrary, varying row multipliers; it is not limited to a constant multiplier.

Consequently, if K>=2 supported cuts occur while advancing just such a unary path, disjoint successive support gaps give

\[
m^{K-1}<\prod_{\text{processed rows}}M_v\le V(S).
\]

For K<=1 the count is already trivial. For an actual source, V(S)<2Q with Q=beta^n+1. At m>=Q^delta this gives a bound depending only on delta. A final step removing a leaf can be represented by q=1; the same bound 1<=D<A still applies. This verifies the unary mechanism, not arbitrary interleaved branches.

## 3. Exact complete-prime-forest counterexample to a per-gap smooth-cost rule

Take true roots of a local complete forest to be 13,37,4999, with rows

\[
13+1=2\cdot7,\quad7+1=2^3,
\qquad37+1=2\cdot19,\quad19+1=2^2\cdot5,
\qquad4999+1=2^3\cdot5^4.
\]

All five ordinary labels 7,13,19,37,4999 are distinct primes; the displayed forest has no ordinary collision. Its complete abundance is

\[
F(S)=\frac{3200000}{2404519}<2.
\]

Use beta=2, gamma=5, d=46, k=20. Then

\[
t=5^{20}-2^{46}=24998687462961,
\qquad17\mid t,
\qquad F(S)<5^{20}/2^{46}<2.
\]

The two cuts A_0=empty and A_2={13,37}, connected by the valid one-vertex chain empty,{13},{13,37}, have:

| Cut | Remaining smooth mass V | Remaining root product R | Delta=V-R | g=gcd(u,Delta) |
|---|---:|---:|---:|---:|
| empty | 3,200,000 | 2,404,519 | 795,481 | 17 |
| {13,37} | 800,000 | 664,867 | 135,133 | 17 |

Here u=5^(k-W(I))R-2^(d+H(I)), computed as an exact positive integer. Thus the modulus 17 recurs after only two rows, whose total smooth multiplier is 2*2=4<17.

The recurrence displays the mechanism explicitly. The first other-root product is 37*4999=184963; the second is 7*4999=34993. Therefore

\[
\Delta_{A_0}-4\Delta_{A_2}
=184963+2\cdot34993
=4999\cdot51,
\]

and 17 divides 51. The other-root cofactor varies during the two-branch update. It cannot be removed as a fixed unit times a geometric-sum defect smaller than the smooth multiplier.

This is a relaxed source profile. It satisfies the complete prime rows, dual residual identities, transfer interval, and m|t, but its roots are not asserted to be the ordinary factorization of 2^n+1. In fact the formal own-charge assignment gives n=56 and direct cross-charge c=15, while 5^15*(13*37*4999) is not 2^56+1. Therefore this example disproves the general-complete-forest claim that every supported gap costs a smooth multiplier exceeding m; it does not disprove an analogous claim using additional genuine-source restrictions, nor a global O_delta(1) count obtained by a different aggregate argument.

## 4. The remaining counting obstacle

For two nested supported cuts A<B, reduce F(B minus A)=a/b. Common cancellation gives m|(a-b), while 1<F(B minus A)<2 gives 0<a-b<b. The reduced denominator b is the product of the initial roots of the changed block: internal ordinary factors cancel using unique supply. Thus m<b, and b is at most the starting frontier product.

Those initial root sets do not form one antichain as the chain advances. A root used in one gap can have descendants used as initial roots in later gaps. Accordingly, the inequalities m<b cannot simply be multiplied and bounded by the source root product. The earlier linear-residue theorem solved this type of overlap only for vertices satisfying its specific congruence m|2p+1; an arbitrary sparse sequence of supported cuts does not imply that congruence.

The new weighted Boolean-code results control a one-step independent family of available vertices, including widths one and two. They do not by themselves control every nested family of arbitrary-depth cuts. No bound for the number of supported cuts on an arbitrary source chain has been proved in this note. No counterexample to such a bound for genuine sources has been found here either.

## 5. Computation provenance

The cheap-return arithmetic was calculated independently with standard-library trial division and Fraction arithmetic. It is also included as a separately labelled relaxed profile in independent_check.py. That script copies fixture-builder infrastructure from this agent's earlier linear_independent_check.py, but implements the new weighted-code checks separately and imports no primary audit. The finite experiment is not used as a proof of any quantified source theorem.
