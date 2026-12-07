# General source coupling: a full Graham proof review and the mixed-charge obstruction

2026-12-07 JST.

**Result:** this attempt did not prove a uniform bound on \(X\), \(a\), or
the support. Graham's original proof was read in full and its path argument
was tested in the present two-source setting. The path estimate extends,
but its decisive numerical gap does not follow from the corresponding
local hypotheses. The exact finite control below demonstrates that
failure. It is not a solution of (E), not a counterexample to H2, and not
claimed as new progress beyond the already recorded local-gap limitations.

No fixed edit bound, numerical bound on actual exponents or primes, or
selection of minimal representatives is used in the argument.

## 1. The primary proof that was checked

S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*,
Fibonacci Quarterly **27** (1989), 317–322,
[original six-page scan](https://www.fq.math.ca/Scanned/27-4/graham.pdf).

The full text was retrieved, and the formula pages 319–321 were also
requested as screenshots. Graham partitions the primes into paths assigned
to Mersenne leaves, bounds each path's abundance, and sharpens the estimates
for small leaves using source information. His theorem classifies the
squarefree odd-part case. The present repeated factor \(5^e\) does not meet
that hypothesis. The relevant obstacle is not failure of the path
partition: introducing mixed \(2,5\) charges changes both the leaf alphabet
and the possible internal steps.

The following deductions for the modified setting are proved directly.

## 2. Exact hypotheses and the path estimate

Assume

\[
(2^a+1)(5^e+1)\prod_{p\in P}(p+1)
=2^{a+1}5^e\prod_{p\in P}p, \tag{E}
\]

with \(a,e\ge1\) and \(P\) a finite set of distinct ordinary primes,
meaning primes outside \(\{2,5\}\). Write

\[
p+1=2^{h(p)}5^{w(p)}\prod_{q\in C(p)}q.
\]

Ordinary valuation one gives complete descending forests, squarefree
ordinary children, and at most one ordinary parent for each label.
Choose one child at each internal vertex. The selected edges partition
the support into disjoint paths starting at leaves. Along a path
\(p_0=\ell,p_1,\ldots,p_r\),

\[
p_{i+1}-1\ge2(p_i-1),\qquad
p_i\ge2^i(\ell-1)+1.
\]

Therefore

\[
\begin{aligned}
\prod_{i=0}^{r}\left(1+\frac1{p_i}\right)
&\le
\prod_{i=0}^{r}
\frac{2^i(\ell-1)+2}{2^i(\ell-1)+1}\\
&=\frac{2^r(\ell+1)}{2^r(\ell-1)+1}
<\frac{\ell+1}{\ell-1}. \tag{1}
\end{aligned}
\]

The telescoping identity is exact. It requires neither bounded path
length nor bounded smooth multipliers. In the present setting a leaf is

\[
\ell=2^h5^w-1,\qquad h\ge1,\quad w\ge0, \tag{2}
\]

so a pure Mersenne-leaf bound cannot be substituted for the sum over all
possible leaves. Internal multipliers can also contain powers of 5.

### The odd-five-source test

If \(e\) is odd in an actual (E), the five source supplies 3. Thus 3 is
an isolated source leaf. No other ordinary row can supply 3, and every
\(p\in P\setminus\{3\}\) is \(1\bmod3\). Every row in this remaining
forest satisfies

\[
h(p)+w(p)\ \text{odd}, \tag{3}
\]

because all ordinary children are \(1\bmod3\) and \(2,5\equiv-1\bmod3\).

A tempting general completion would be to show that every such
3-free ordinary forest has abundance strictly below \(3/2\), leaving
a gap below 2 after multiplication by \(F(\{3\})=4/3\).
That proposed local inequality is false.

## 3. Exact counterexample to the proposed local \(3/2\) bound

For each row of the table below, the listed labels form a unary path
from its leaf to its root. For adjacent labels \(q,p\), the ordinary part
of \(p+1\) is exactly \(q\). The other factor is \(2^h5^w\). The first
label's successor is completely \(2,5\)-smooth.

| Path | Total \(H\) | Total \(W\) | Exact path abundance |
|---|---:|---:|---:|
| \(7,13,103,823,41149\) | 11 | 2 | \(51200/41149\) |
| \(19,37,73,1459,2917\) | 7 | 2 | \(3200/2917\) |
| \(31,61,487,9739,19477,38953\) | 13 | 1 | \(40960/38953\) |
| \(79,157,313,2503,20023\) | 12 | 1 | \(20480/20023\) |
| \(127,2539,5077\) | 10 | 1 | \(5120/5077\) |
| \(199,397,12703\) | 9 | 2 | \(12800/12703\) |
| \(499,997,1993\) | 4 | 3 | \(2000/1993\) |
| \(1249,24979,49957\) | 4 | 5 | \(50000/49957\) |
| \(1279,2557,5113,40903\) | 13 | 1 | \(40960/40903\) |

These are 37 distinct genuine primes, all \(1\bmod3\). The paths are
disjoint; there are no ordinary squares, branching ambiguities, or
double supplies. They form a complete locally admissible ordinary
forest \(S\) with \(H(S)=83,W(S)=18\).

For a unary path with root \(r\), multiplication of its exact rows gives
\(F=2^H5^W/r\), explaining every fraction in the table. Their product is

\[
F(S)=
\frac{36893488147419103232000000000000000000}
{24588840260450069505279209656694324311},
\]

and exact subtraction gives

\[
\boxed{
F(S)-\frac32=
\frac{20455513487997948162371029917027067}
{49177680520900139010558419313388648622}>0.
} \tag{4}
\]

Adjoining the isolated leaf 3 yields a complete ordinary prime forest
with 3 a root, all other labels \(1\bmod3\), and

\[
\boxed{
F(S\cup\{3\})-2=
\frac{40911026975995896324742059834054134}
{73766520781350208515837628970082972933}>0.
} \tag{5}
\]

Consequently no refinement of the local path bounds alone can prove
the proposed \(3/2\) inequality on this entire class: the actual
finite forest already exceeds that value.

This says nothing about existence of a local infinite forest with
abundance exactly 2, or about a strict gap for a narrower source-compatible
class with \(F<2\). Neither is supplied by the counterexample.

## 4. Both source equations remain indispensable

Let a finite complete ordinary forest \(P\) have row sums \(H,W\) and
root product \(R\). If it is part of an (E) solution, valuation balance
first requires

\[
a=H,\qquad e=W+c,\qquad c=v_5(2^H+1). \tag{6}
\]

Its roots must also partition into two source products \(R_2,R_5\)
with

\[
\boxed{
5^cR_2=2^H+1,\qquad
2R_5=5^{W+c}+1,\qquad R_2R_5=R.
} \tag{7}
\]

These are complete equalities, not merely divisibility tests for selected
roots. They are necessary. Together with the exact rows and the given
partition they are also sufficient for (E), by cancellation of every
ordinary parent-child edge.

For the control \(P=S\cup\{3\}\), the row sums are \(H=85,W=18\).
Since \(85\) is odd, \(c=v_5(2^{85}+1)=0\); (6) would give \(a=85,e=18\).
The control even meets these distinguished-prime budgets. It fails
ordinary source supply explicitly:

\[
13\mid5^{18}+1,\qquad 13\mid103+1.
\]

The first divisibility follows from \(18/2\) odd and
\(5^2+1=2\cdot13\); the second is \(103+1=8\cdot13\).
Thus the required source would supply 13 a second time. This is an
explicit reason it is not (E), independent of its excessive abundance.
It also has \(e<41\), so it is outside the assigned H2 domain.

For general supports, (7) is exactly the information a successful
extension must retain while optimizing path abundance. No argument
was found that converts those simultaneous equalities into an absolute
bound on the number of paths, their charges, or \(X\). Replacing them
by the totals in (6), by mod-3 restrictions, or by a prescribed isolated
leaf 3 loses essential information.

## 5. Comparison with the prior record

The new primary-source read does not justify claiming a new general
obstruction. The targeted saved-ledger check recovered earlier work that
already distinguishes the same boundaries:

* The all-packet-cut report of 2026-12-04 records a rational bound
  \(F<1.9842\) when 3 and 13 are sourced, including the prior exclusion
  of odd \(a\) with \(e\equiv2\bmod4\) in the H2 domain.
  It also records failure of the corresponding source-313 local
  abundance bound without actual source factorization.
* The first-high-frontier report of 2026-12-04 already derives mandatory
  low leaves and parents in the odd-\(e\) branch using rigorous
  completion bounds. Therefore rediscovering small mandatory leaves
  or the 3-and-13 gap is not counted as new progress.
* The present 37-label control is an independent, fully explicit check
  of a failed proposed local inequality, not a claim that the archival
  local-gap obstruction was previously unknown.

These comparisons used the saved ledger entries with precise report
identifiers. Their entire original proofs were not newly re-read here.

## 6. Verification, limits, and files

The executable [deep_global_control.py](deep_global_control.py) uses only
standard Python integers and rational fractions. It checks all 37 labels
by complete trial division, all exact rows, label distinctness, the
mod-3 condition, both charge sums, every path fraction, and the strict
inequalities (4)–(5). It also verifies the explicit source collision.
The exact output is [deep_global_control.json](deep_global_control.json).

A diagnostic enumeration below 100000 suggested the control. That
cutoff is not an assumption in any claimed theorem or a bound on actual
solutions. The final control checker does not enumerate candidate
solutions and requires only the listed finite arithmetic. No further
finite search was pursued once the intended local inequality was
disproved.

There is no new unconditional upper bound for H2 in this report. The
general source-coupling argument remains unfinished at (7). No arbitrary
cutoff, bounded edit assumption, or claim about infinitely many
non-Wieferich or smooth-minus-one primes was inserted to close it.
No remote write, Lean kernel invocation, or official submission was made.

### Source map

1. Exact assigned H2: saved declaration, Git blob
   b9ea54b770ec502f2dc5884bfa3e4178546b9985.
2. Graham's original paper: primary scan linked in Section 1, all six
   pages read. No hypothesis permitting a repeated odd prime is
   attributed to that theorem.
3. [All-packet-cut report](https://github.com/miracleyacchi-lab/open-math-research/blob/8792ddfd354b380e7134bacc262e7200d69fa4c1/Erdos1052/Reports/all-packet-cut-20261204/PROOF.md),
   blob 8e71dfa9761034007194d8840ad2e8779306d883; comparison by its saved
   ledger entry.
4. [First-high-frontier report](https://github.com/miracleyacchi-lab/open-math-research/blob/88720e0b282113f350bbed505954c1514d8df34b/Erdos1052/Reports/first-high-frontier-20261204/PROOF.md),
   blob 866c43f0eda8c749c4de67682592f24216b526d2; comparison by its saved
   ledger entry.
5. Local companion deep_structural_attempt.md: Proposition 2.1 and the
   frontier recurrence in Section 4 were independently reviewed.
   Charge-preserving WQO extraction and
   \(d'=(d+CB)/2^h\) are valid in their stated scope. No arithmetic
   monotonicity or full H2 conclusion follows from that review.

