# Assigned H2: unbounded-transfer audit of rectangular reconstruction

2026-12-07. Exact assigned target:
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`.

The target asks for one absolute upper bound on a for **every** qualifying solution, with e>=41 and even e included. This note does not prove that bound. It records one complete consequence of the new rectangular reconstruction theorem, and an exact reason why the presently available edit-count bound cannot make that theorem unconditional.

## 1. Inputs read

- Fresh ledger blob `e762e5346d7ef1c07f7f5304ae4c2e1db745387f`, including the full signed-edit-rectangle entry.
- Complete primary `Reports/signed-edit-rectangle-20261207/PROOF.md`, blob `f873b0b855dad11ba9142f9b9a2e4cf10f18975a`.
- Complete local primary `new_continuity_sources/C13_joint-charge-elimination-20261205_PROOF.md`, blob `9461db07137f07b5d93248f96fab2351f4b233a0`.
- Previous bounded-X audit, which states the inherited five-side bound
  e<=5^X (X+floor(log_5(3X))). No stronger bound on a at fixed e is assumed.

Only the new shared repository was read. No remote mutation, official submission, or checker run was made by this reviewer.

Throughout, an exact balance is

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,
\tag{E}
\]

with a,e positive and P a finite set of distinct primes outside {2,5}. Let

\[
A=a\log2,\quad E_5=e\log5,
\]

and use primes for the second endpoint. Every ordinary row has fixed intrinsic charges h(p)=v2(p+1), w(p)=v5(p+1). Whole-balance valuations give H(P)=a and c+W(P)=e, with c=v5(2^a+1). The inherited all-e 41 exclusion gives c<=1.

## 2. Exact phase components and the limitation of rectangle iteration

For an admissible intrinsic binary source forest, define

\[
X_2(a)=v_5(2^a+1)+W(D_2(a)),\qquad
Y_2(a)=a-H(D_2(a)).
\]

For an admissible intrinsic five-source forest, define

\[
X_5(e)=e-W(D_5(e)),\qquad Y_5(e)=H(D_5(e)).
\]

The pair (a,e) gives an exact balance precisely when these ordered signatures agree and the two complete ordinary forests are disjoint. Necessity is the usual source cancellation. Conversely, disjointness makes every ordinary valuation equal to one, and signature matching makes the 2- and 5-valuations agree, proving (E). The separate literal H2 predicates on a and e can then be imposed.

It follows that every rectangle of actual solutions lies within a single signature (X,Y). A reconstruction operation cannot change X. This is a genuine limitation of an argument based only on repeatedly reconstructing rectangles: solutions drawn from distinct transfer values do not supply a cross-phase rectangle.

The explicit separation inequalities between distinct phase components remain useful, but they require control of the genuine edit count. The source matching statement does not provide such control, and equal signatures alone do not imply the cross-disjointness needed to complete a rectangle.

## 3. The natural edit-count upper bound makes the rectangle test vacuous

Let

\[
k=|P\mathbin\triangle P'|>0,
\quad u=\min(a,a'),\quad v=\max(a,a').
\]

The obvious intrinsic bound is k<=a+a', since each ordinary vertex contributes at least one to H(P) or H(P').

First simplify the known five-side bound. For X>=1, 3X<5^X, so floor(log_5(3X))<=X. Also

\[
2X\le Y=\lfloor X\log_2 5\rfloor\le a,
\qquad 5^X<2^{Y+1}\le2^{a+1}.
\]

Hence every exact balance covered by that bound satisfies

\[
\boxed{e<a\,2^{a+1}.}
\tag{1}
\]

The rectangle theorem states, whenever it does not reconstruct a rectangle,

\[
\min(e,e')\log5\le2^k v\log2+C_k,
\qquad
u\log2\le2^k\max(e,e')\log5+C_k,
\tag{2}
\]

where C_k=log4+2^k log2+(2^k-1)log(5k)>0.

**Proposition.** If k>=u+3, both inequalities (2) are already automatic from (1). Thus the quantitative reconstruction trigger cannot fire in this edit range.

**Proof.** Choose the endpoint whose binary exponent is u. Its five-exponent satisfies (1), so

\[
\min(e,e')\log5<u\,2^{u+1}\log5.
\]

On the other hand,

\[
2^k v\log2\ge2^{u+3}u\log2
>u\,2^{u+1}\log5,
\]

because 4 log2=log16>log5. This proves the first inequality, even without C_k. For the second, max(e,e')>=1 and 2^k>=u imply

\[
2^k\max(e,e')\log5>u\log2.
\]

This proves the proposition.

For exact H2, e>=41 and the five-side bound imply X>=2 and a>=4. Therefore K=a+a' always satisfies K>=u+3. Replacing k by this valid but weak upper bound makes both rectangle consequences automatic for all H2 pairs. Such a substitution cannot yield a new restriction, much less an absolute upper bound on a.

This does **not** say that the original theorem is useless when the actual k is small, or that rectangles cannot exist in the large-edit range. It says precisely that their existence cannot be forced there by the displayed threshold test, and that the row budget alone does not enter the useful range.

## 4. A complete consequence: bounded-edit phase changes force a balanced endpoint

Here is an additional theorem obtained by combining the actual rectangle result with joint charge elimination. It applies to incomparable supports and does not assume that either solution has comparable source sizes.

**Theorem.** For every fixed integer K>=1 there exist ineffective constants delta_K>0 and M_K such that the following holds. If two exact balances satisfy

\[
|P\mathbin\triangle P'|\le K,\qquad X\ne X',
\qquad M=\max(A,E_5,A',E'_5)\ge M_K,
\]

then at least one endpoint has both source logarithms at least delta_K M. In particular that endpoint's two source logarithms have ratio bounded above by 1/delta_K.

### Step 1: uniform residual charge

The inherited joint-charge-elimination theorem, with at most K marked vertices and source-root logarithmic fraction 1/2, gives epsilon_K>0 such that a sufficiently large complete source of logarithmic size S leaves combined row charge at least epsilon_K S outside any K marked vertices. Choose epsilon_K<=1/2 and the smaller valid constant for the two bases.

This applies to the full binary source: its ordinary root product is (2^a+1)/5^c with c<=1, so its logarithm is at least A-log5 and eventually at least A/2. The full five source has ordinary root product (5^e+1)/2 and similarly has at least half its source logarithmic size. Constants are uniform in transfer, forest size, and the other exponent.

Mark the genuinely lost vertices in the selected old source. Its unmarked vertices belong to P intersect P'. Their row charges are intrinsic, independent of their source colours at either endpoint.

If the selected source is old five, its unmarked dyadic charge is at most A and its unmarked five-charge is at most E'_5. Consequently

\[
\epsilon_K E_5\le A+E'_5.
\tag{3}
\]

If it is old binary, bound the unmarked dyadic charge using P' and the five-charge using P, obtaining

\[
\epsilon_K A\le A'+E_5.
\tag{4}
\]

There are identical reversed-endpoint inequalities for sufficiently large selected new sources. No support inclusion or colour agreement is required in (3)–(4).

### Step 2: use the rectangle alternative

Changed X implies both a!=a' and e!=e', because each phase is intrinsic to either exponent. It also excludes a reconstructed rectangle. Thus, with

\[
B_K=2^K,\qquad
C_K=\log4+2^K\log2+(2^K-1)\log(5K),
\]

the rectangle theorem gives

\[
\min(E_5,E'_5)\le B_K\max(A,A')+C_K,
\]

\[
\min(A,A')\le B_K\max(E_5,E'_5)+C_K.
\tag{5}
\]

Suppose first that M=E_5. If A>=epsilon_K M/2, the old endpoint is already balanced. Otherwise (3) gives E'_5>=epsilon_K M/2. Since M>=E'_5, the first inequality in (5), for M>=4C_K/epsilon_K, gives

\[
\max(A,A')\ge\frac{\epsilon_K}{4B_K}M.
\]

If this maximum occurs at A, the old endpoint has both source logarithms at least epsilon_K M/(4B_K). If it occurs at A', the new endpoint does, because E'_5>=epsilon_K M/2. Thus delta_K=epsilon_K/(4B_K) works. The case M=A uses (4) and the second inequality in (5). If the maximum is at a new endpoint, interchange endpoints. This proves the theorem.

### Consequence and exact limit

A sequence with bounded consecutive genuine edit counts and with

\[
\frac{\min(a_j\log2,e_j\log5)}
{\max(a_j\log2,e_j\log5)}\longrightarrow0
\]

cannot have infinitely many transfer changes once its maximum source sizes tend to infinity. Otherwise the theorem supplies balanced endpoints arbitrarily far along the sequence. In particular such an increasingly skew bounded-edit sequence cannot have X_j tending to infinity.

This removes a source-comparability premise in that particular bounded-edit application. It does not bound edit counts in an arbitrary infinite family, and it does not exclude bounded-edit sequences with repeatedly balanced endpoints. Therefore it does not prove the unbounded-X part of H2.

## 5. Why minimizing a at each e is not the target statement

The rectangle theorem correctly applies to selected endpoints that each minimize a at their respective e: a rectangle would give a smaller a at one of those e. However an upper bound on those minima does not bound every member of each fixed-e fibre. The assigned H2 conclusion quantifies over all a,e,P; it is not a statement about one selected representative per e.

An argument through minimal representatives would need an additional theorem controlling the entire fibre above its minimum. That is precisely part of the unresolved fixed-e/bounded-X problem. It cannot be silently substituted for the target quantifier.

Likewise, passing to an inclusion-minimal support does not justify bounding the original support. Ordinary supply gives uniqueness at a fixed pair (a,e), but supplies no monotonic containment relation between different pairs and no uniform bound on the length or size of an extension from a minimal support.

## 6. Status of the attempted completion

The rigorous deductions above do not supply either a uniform bound on X or a uniform bound on a at fixed X. The direct rectangle-completion route fails for a specific reason: its useful comparison range needs actual edit-count control, and the only unconditional row-budget substitute makes its inequalities automatic. Joint charge elimination excludes some proposed skew bounded-edit escapes but leaves balanced or large-edit escape untouched.

There is consequently no complete proof of the assigned H2 in this note. No finite computation is presented as establishing such a proof. The new theorem in section 4 is a paper consequence of the cited prior analytic theorem plus the elementary rectangle theorem, not a new formal verification of either.
