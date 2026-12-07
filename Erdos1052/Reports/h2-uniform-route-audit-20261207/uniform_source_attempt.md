# Paired-source and aggregate 5-adic attempt

2026-12-07 JST. **Outcome: no proof of the original H2, no uniform bound on
\(a\), \(e\), \(X\), or the number of leaves.** This note records the exact
remaining step of a source-based attempt. It does not count inherited source
lemmas, another conditional bound, or finite exclusions as progress toward
completion.

## 1. Exact setting

Retain the original target
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`
(literal declaration blob `b9ea54b770ec502f2dc5884bfa3e4178546b9985`). Both
parities of \(e\) and every displayed H2 filter remain in force. The algebraic
argument below uses the necessary exact equation

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p,                 \tag{E}
\]

where \(a,e\ge1\) and \(P\) consists of distinct primes outside \(\{2,5\}\).
For each ordinary vertex write its complete row as

\[
p+1=2^{h(p)}5^{w(p)}Q(p),\qquad
Q(p)=\prod_{q\in C(p)}q.
\]

Ordinary valuation one makes every child supply unique. In particular,
the ordinary roots dividing \(5^e+1\) are distinct, and their product is
exactly \((5^e+1)/2\), since \(v_2(5^e+1)=1\). The argument always retains
this full product equality; a selected-root divisibility test is weaker.

## 2. Source-order route: the sign mismatch remains

If \(p\mid5^e+1\), the order of 5 modulo \(p\) has 2-adic valuation
\(v_2(e)+1\). A primitive root divisor has order \(2e\), and hence
\(2e\mid p-1\). This constrains \(p-1\). The complete ordinary forest
instead descends through \(p+1\). For example, if an odd prime \(q\mid e\)
and \(p\) is primitive, then \(p+1\equiv2\pmod q\); the order statement
does not supply \(q\) as an ordinary child. No implication forcing a repeated
ordinary supply was established for arbitrary large allowed prime exponents.

The quadratic-character refinement is correct but insufficient. If
\(w(p)>0\), then \(p\equiv-1\pmod5\), so quadratic reciprocity gives
\((5/p)=1\). Therefore the order of 5 divides \((p-1)/2\), giving

\[
2^{v_2(e)+2}\mid p-1,\qquad h(p)=1.        \tag{1}
\]

If \(e\) is even, every five-source root already has \(h=1\), whether
charged or not. These facts constrain the root rows but put no bound on
their ordinary child products.

## 3. The leaf gcd observation is inherited, not a new result

A charged root which is also a leaf has
\(p=2\cdot5^w-1\). Primality forces \(w\) even: for odd \(w\) the displayed
integer is divisible by 3 and is greater than 3. Raising
\(2\equiv5^{-w}\pmod p\) to the power \(e\) consequently gives
\(2^e\equiv1\pmod p\). Thus the product \(M_5\) of all such roots divides

\[
\gcd(2^e-1,5^e+1).                        \tag{2}
\]

The Bugeaud–Corvaja–Zannier theorem implies \(\log M_5=o(e)\). The
archive already proves this in `root_core_packet_cap_20261202`, including
the consequent concentration of five-source logarithmic size in the
remaining root core. The saved ledger entry identifies its proof blob as
`5b759718b9c1e58cbdecfe99f2e285e7b8377992`; that ledger entry was reread in
this turn. Attempts to retrieve its historical report commit from the two
known repositories returned 404, so no fresh full read of that old report
is claimed here. Formula (2) was independently checked by the proof above.

For a fixed ordinary child product \(Q\), (1) similarly gives

\[
p=2Q5^w-1,\quad p\mid5^e+1
\quad\Longrightarrow\quad
p\mid\gcd\bigl((2Q)^{2e}-1,5^{2e}-1\bigr). \tag{3}
\]

The bases \(2Q\) and 5 are multiplicatively independent. Hence a fixed
finite collection of child products contributes only \(o(e)\) logarithmic
root size, by applying the same gcd theorem to each fixed base. This does
not control moving child products. Moreover, uniqueness of ordinary supply
already allows at most one root for each nontrivial fixed \(Q\): two roots
with that same \(Q>1\) would share an ordinary child. The apparent extension
therefore does not remove the unbounded core condition.

## 4. Aggregate 5-adic identity without a root-count assumption

Partition all five-source ordinary roots into the uncharged roots, of
product \(U\), and the charged roots \(p_1,\ldots,p_r\). The empty product
\(U=1\) is allowed in the notation. By (1), write

\[
p_i=A_i5^{w_i}-1,\quad A_i=2Q_i,\quad w_i\ge1.
\]

The source equality is

\[
\boxed{2U\prod_{i=1}^{r}(A_i5^{w_i}-1)=5^e+1.} \tag{4}
\]

The order of the roots is arbitrary; choose \(w_1\le\cdots\le w_r\).
The full valuation balance in (E) gives each \(w_i\le e\). For
\(1\le j\le r\), set \(V_j=U\prod_{i<j}p_i\). Reducing (4) modulo
\(5^{w_j}\) gives the exact necessary divisibility

\[
\boxed{5^{w_j}\mid 2(-1)^{r-j+1}V_j-1.}   \tag{5}
\]

The integer on the right is nonzero, because \(2V_j\) is a positive even
integer. Consequently

\[
w_j\le\log_5(2V_j+1).                    \tag{6}
\]

In particular, if \(r>0\), then \(w_1\le\log_5(2U+1)\). Also \(U=1\)
is impossible: already (4) modulo 5 would require
\(2(-1)^r\equiv1\pmod5\). Thus some five-source root must be uncharged.
This is an elementary restriction, not an upper bound on its size.

For clarity, the strongest direct iteration obtained from (6) still
depends on the roots. Put
\(b=\log_5(2U+1)\), \(D_i=\log_5 A_i\), and
\(S_j=w_1+\cdots+w_j\). Since
\(2V_j+1\le(2U+1)\prod_{i<j}p_i\) and
\(p_i<A_i5^{w_i}\), (6) implies

\[
S_j\le2S_{j-1}+b+\sum_{i<j}D_i,
\]

and hence, by induction,

\[
S_r\le(2^r-1)b+
\sum_{i=1}^{r-1}(2^{r-i}-1)D_i.            \tag{7}
\]

No upper bound for \(r\), \(U\), or the \(Q_i\) has been derived from
H2. The right side of (7) therefore remains solution-dependent and can
grow with every one of these quantities. Furthermore \(S_r\) counts
only the charges at the five-source roots; the complete charge also
includes all descendants. Bounding (7) alone would not bound that
descendant contribution. The binary source equality has not supplied
the missing uniform control. Thus (4)–(7) do not establish an upper bound
for \(X\), for the number of leaves, or for \(a\).

## 5. Current primary literature and decision

Mason Hargrave, *Unitary perfect numbers with nearly squarefree odd part*,
paper version 2, in [Zenodo record 24734755](https://zenodo.org/records/24734755),
was supplied locally by the parent after retrieval and hash verification
in this turn. I read §9.2 and §§11–12 in the extracted text. Section 9.2
explicitly leaves arbitrary \(5^e\) open and explains why its mass bound
does not close the remaining margin. Sections 11 and 12 preserve the
multiple-chain and unrestricted-shape gaps. Section 12.1 identifies the
same mismatch between primitive-divisor information in \(p-1\) and
collision information in \(p+1\). This is a reading of the primary
preprint, not an independent rerun of its Lean or computer-assisted claims.

For the precise gcd theorem used in §3, the primary author statement is
[P. Corvaja, *GCD estimates in arithmetic and geometry*](https://www.rnta.eu/9MSRNTA/Corvaja.pdf):
for fixed multiplicatively independent integers \(a,b>1\) and every
\(\varepsilon>0\), \(\gcd(a^n-1,b^n-1)<\exp(\varepsilon n)\) for all
sufficiently large \(n\). The original article is Y. Bugeaud,
P. Corvaja and U. Zannier, *Mathematische Zeitschrift* **243** (2003),
79–84, [DOI 10.1007/s00209-002-0449-z](https://doi.org/10.1007/s00209-002-0449-z).
The original author-hosted PostScript did not render through the web
tool; the coauthor's complete one-page theorem statement was read. No
effective cutoff is asserted.

The source route has been taken through its exact aggregate identity.
Its missing step is arithmetic control of large, moving nonleaf cores
across both complete source equations. Extending a numerical sieve or
repackaging (7) with additional bounds would not supply that step.
This attempt therefore remains unsuccessful for the original H2.
No new finite H2 exclusions, external submission, or Lean kernel run
are claimed.
