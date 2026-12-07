# General transfer attempt: abundance compactness and the source defect

2026-12-07 JST.

**Outcome:** no absolute bound on \(X\), \(a\), or the support was proved.
This attempt uses the exact equations without a fixed edit budget, an
arbitrary exponent or prime cutoff, or a choice of minimal representatives.
It identifies the unclosed step in a proposed general argument. The finite
controls below refute invalid intermediate assertions; they are not new
exclusions of H2 exponents.

## 1. Exact setting

For positive \(a,e\) and a finite set \(P\) of distinct primes outside
\(\{2,5\}\), assume

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p. \tag{E}
\]

Each ordinary prime has exactly one supplier. Its complete ordinary
children give

\[
p+1=M(p)\prod_{q\in C(p)}q,\qquad
M(p)=2^{h(p)}5^{w(p)},\quad h(p)\ge1,\ w(p)\ge0. \tag{1}
\]

Children are smaller than parents, the ordinary parts of successors are squarefree,
and each child has at most one ordinary parent. Put

\[
F(S)=\prod_{p\in S}(1+1/p),\quad
H(S)=\sum_{p\in S}h(p),\quad W(S)=\sum_{p\in S}w(p).
\]

The exact global identity is

\[
F(P)=\frac{2}{(1+2^{-a})(1+5^{-e})}<2. \tag{2}
\]

The inherited \(X\le\min(a,e)\) implies that an unbounded-\(X\) family
has a subsequence with \(a,e\to\infty\) and \(F(P)\to2\).

## 2. The valid compactness conclusion

The inherited uniform tail bound is

\[
\log F(\{p\in P:p>2^b\})
\le E_b:=\frac{2b^2+6b+8}{2^b},\qquad b\ge1. \tag{3}
\]

It holds for every complete ordinary forest satisfying (1) and unique
supply, without assuming \(F(P)<2\) or bounded charge.

**Proof.** Choose one child at each internal vertex. The selected edges
partition the forest into disjoint paths starting at leaves. Along each
path, \(p_{\rm parent}-1\ge2(p_{\rm child}-1)\). For its leaf \(\ell\),
the reciprocal sum of labels greater than \(2^b\) is at most
\(4/\max(2^b,\ell+1)\). Distinct leaves have distinct
\(\ell+1=2^h5^w\), \(h\ge1,w\ge0\). There are at most \(m\) pairs with
\(h+w=m\), and \(2^h5^w\ge2^m\). Summing therefore gives

\[
4\left(\frac{b(b+1)}{2\,2^b}
+\sum_{m>b}\frac m{2^m}\right)
=\frac{2b^2+6b+8}{2^b}.
\]

Use \(\log(1+1/p)\le1/p\). \(\square\)

For exact solutions with \(a_j,e_j\to\infty\), take a diagonal subsequence
on which membership of each ordinary prime is eventually constant.
Let \(P_\infty\) be the set of eventually present primes. Every violation
of local closure, squarefreeness, or parent uniqueness has a finite
witness, so all these properties survive in \(P_\infty\). For fixed \(b\),
the product over labels at most \(2^b\) is eventually constant; (3)
controls the remaining tails uniformly. Hence

\[
\boxed{F(P_\infty)=\lim_jF(P_j)=2.} \tag{4}
\]

This is a **genuine prime** limit, not a relaxed-label construction.
The infinite product converges.

The set \(P_\infty\) is infinite. A nonempty finite ordinary-prime set
cannot have \(F=2\): its largest prime \(p\) divides a denominator and
none of the numerators \(q+1\). Indeed \(q+1\le p+1<2p\), and
\(q+1=p\) would make \(q=p-1\) an even ordinary prime. The empty product
is 1.

The missing assertion is that **no infinite genuine complete ordinary
forest with unique ordinary supply has abundance 2**. No proof of this
assertion was obtained. It is a stronger sufficient condition for
excluding simultaneous \(a,e\to\infty\), not a condition proved
equivalent to H2. It would not itself settle bounded \(e\) with
unbounded \(a\).

The prior analytic-component-limits record constructs rational-value
examples only with relaxed integer labels. It neither proves nor
disproves the missing genuine-prime assertion. Transcendence of an
associated analytic function also does not exclude its taking the
rational value \(1/2\) at one specified point.

## 3. A strict abundance gap does not follow automatically

For the class restricted by \(F<2\), compactness gives a limit in the
closed class \(F\le2\), not strict inequality. Proving \(\sup F<2\)
requires excluding equality in that closure, which is the unproved
assertion after (4).

Without the restriction \(F<2\), even the proposed upper bound is false.
Let

\[
P_0=\{3,7,11,13,19,37,79,109,157,313\}.
\]

Its exact successor rows are

| \(p\) | \(p+1\) |
|---:|---|
| 3 | \(2^2\) |
| 7 | \(2^3\) |
| 11 | \(2^2\cdot3\) |
| 13 | \(2\cdot7\) |
| 19 | \(2^2\cdot5\) |
| 37 | \(2\cdot19\) |
| 79 | \(2^4\cdot5\) |
| 109 | \(2\cdot5\cdot11\) |
| 157 | \(2\cdot79\) |
| 313 | \(2\cdot157\) |

All labels are prime and ordinary supply is unique. Together with

\[
2^{18}+1=5\cdot13\cdot37\cdot109,\qquad 5^4+1=2\cdot313,
\]

the row sums \(H(P_0)=18,W(P_0)=3\) give an actual positive (E)
control with \(a=18,e=4\). Adjoin the independent prime leaf 31,
whose successor is \(2^5\). Local closure and non-collision still hold,
but

\[
F(P_0\cup\{31\})
=\frac{1048576000}{508718587}
=2+\frac{31138826}{508718587}>2. \tag{5}
\]

This enlarged forest is **not** an (E) solution. It only refutes a local
upper-bound assertion. It does not refute a strict gap within \(F<2\)
or construct an infinite abundance-2 forest. The original control has
\(e=4\), outside the literal H2 domain.

## 4. Exact source information does not survive this limit

Thin the sequence further so that, for each fixed prime \(p\), the two
predicates \(p\mid2^{a_j}+1\) and \(p\mid5^{e_j}+1\) stabilize. A prime
\(p\in P_\infty\) with no ordinary parent in the limiting graph can be:

1. eventually supplied by the binary source;
2. eventually supplied by the five source; or
3. supplied by ordinary parents \(q_j\to\infty\).

These alternatives exhaust exact supply. In the third case, a bounded
subsequence of parents would contain a fixed parent, which would belong
to the limit and contradict the absence of a limiting parent.

A limiting root therefore need not be a persistent actual source root.
One cannot assign it a source-order condition merely because it is a
root after taking the limit. The total source products and the smooth
charges \(a_j,e_j\) have no fixed finite counterparts under this
pointwise convergence. Equation (4) retains less information than the
two exact source equations.

This does not establish escaping parents in an actual divergent family.
It identifies a possibility not ruled out by compactness, which cannot
silently be replaced by persistent source supply.

## 5. The global integer deficit is not a decreasing measure

For a nonempty downward-closed subset \(C\) of an actual support, let
\(R_C\) be the product of its roots within \(C\). Internal cancellation
gives

\[
A_C=2^{H(C)}5^{W(C)},\qquad F(C)=A_C/R_C.
\]

Since \(H(C)\ge1\) and \(F(C)<2\),

\[
D_C=R_C-A_C/2 \tag{6}
\]

is a positive integer. Add a vertex \(p\) above current roots with
product \(B\), where \(p+1=MB\). Then

\[
R_{C\cup\{p\}}=\frac{R_C}{B}(MB-1),\qquad
A_{C\cup\{p\}}=MA_C,
\]
so
\[
\boxed{D_{C\cup\{p\}}=MD_C-R_C/B.} \tag{7}
\]

Both signs of change occur among downward-closed subsets of the
genuine control \(P_0\):

| \(C\) | \(A_C\) | \(R_C\) | \(D_C\) |
|---|---:|---:|---:|
| \(\{3\}\) | 4 | 3 | 1 |
| \(\{3,7\}\) | 32 | 21 | 5 |
| \(P_0\setminus\{157,313\}\) | 8192000 | 4141891 | 45891 |
| \(P_0\setminus\{313\}\) | 16384000 | 8231353 | 39353 |
| \(P_0\) | 32768000 | 16410277 | 26277 |

Thus positivity and integrality do not supply the proposed decreasing
well-founded measure. The real quantity \(2-F(C)\) decreases under
addition, but a decreasing positive rational sequence need not have
uniformly bounded length.

At the complete support, \(c=v_5(2^a+1)\) gives exactly

\[
R_P=\frac{(2^a+1)(5^e+1)}{2\cdot5^c},\qquad
\boxed{D_P=\frac{2^a+5^e+1}{2\cdot5^c}.} \tag{8}
\]

Small real abundance deficit does not mean a small integer deficit
numerator. With the inherited \(c\le1\), (8) grows when either exponent
grows. That defeats this bounded-state argument; it is not a
contradiction to (E).

## 6. Eliminating a path changes the source coefficient 1

For an ancestor path in an actual source forest, write

\[
p_1+1=M_1B,\qquad p_{i+1}+1=m_ip_i,\quad m_i\ge2. \tag{9}
\]

Here \(m_i\) includes smooth factors and all side children not on the
path. Starting with \(G=D=1\), update

\[
(G,D)\longmapsto(m_iG,m_iD+1).
\]

Induction gives \(p_r=M_1GB-D\). If \(p_r\) is a source root and
\(C_0=(\beta^n+1)/p_r\), then

\[
\boxed{\beta^n+(1+C_0D)=C_0M_1GB.} \tag{10}
\]

The original coefficient 1 becomes the variable coefficient \(1+C_0D\).
Even a single row gives \(1+C_0\). The elementary inequality
\(D+1\le2G\) does not bound \(G\) or \(C_0\).

The prior source-scale boundary argument controls these coefficients
when a bottom label is already almost as large as its own source;
then \(\log C_0,\log G,\log D=o(n)\). No such conclusion was derived
from (E) for arbitrary cuts here. Applying a fixed-coefficient or
slow-moving coefficient theorem without that bound would leave its
hypothesis unchecked.

Formula (10) remains valid for variable pure paths and side branches,
but supplies no finite state space and no recurrence contradiction.
The existing single-prime-ray result uses additional rational-limit
reasoning; retaining the original source coefficient 1 in notation
does not extend it to arbitrary independent paths.

## 7. Remaining step and verification scope

The general attempt stops at a precise point: local non-collision and
the exact total deficit give compactness, but neither exclude a
source-compatible unbounded family nor control the variable coefficients
created by path elimination. No absolute count bound or decreasing
integer invariant closing that point was established.

The arithmetic controls in Sections 3 and 5 were checked with standard
Python integers and rational fractions; all eleven prime labels were
checked by complete trial division. They only falsify intermediate
assertions. There was no source-factor search, imposed search ceiling,
new Lean kernel run, remote write, or official submission.

### Sources and provenance

* Exact target: unchanged saved declaration, Git blob
  b9ea54b770ec502f2dc5884bfa3e4178546b9985, retaining the universal
  quantifier and even \(e\ge41\).
* The inherited tail estimate was read in the local primary
  [TAIL.md](https://github.com/miracleyacchi-lab/open-math-research/blob/ebd5421a47a724ae046024115785a43621d8e9f3/Erdos1052/Reports/joint-uncoloured-core-20261206/TAIL.md)
  and independently rederived in Section 2.
* The affine elimination was read in the
  [source-boundary proof](https://github.com/miracleyacchi-lab/open-math-research/blob/1b0a0e1fb7ec9d204597d895021d791022cd223f/Erdos1052/Reports/source-boundary-20261207/README.md) and
  [independent derivation](https://github.com/miracleyacchi-lab/open-math-research/blob/1b0a0e1fb7ec9d204597d895021d791022cd223f/Erdos1052/Reports/source-boundary-20261207/new_unbounded_attempt.md).
  Section 6 uses its elementary identity, not a new analytic theorem.
* The analytic-component-limits report, blob
  eec2f3c343a851d86e4c74d7029743b4c892fd8f, and prime-reuse-ray report,
  blob 282432a4082dcc0fdeccf5737f66f5b0470d9c18, were compared through
  their saved ledger entries for their stated scope. No new full
  primary-proof review or multiray theorem is claimed.

No absolute bound or completed H2 proof is claimed.

