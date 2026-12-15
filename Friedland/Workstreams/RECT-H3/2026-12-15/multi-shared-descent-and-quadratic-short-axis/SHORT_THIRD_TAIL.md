# Explicit no-seed short-third theorem

Assume \(a\ge4\), \(s=c-b\in[1,a-3]\), and the strict H3 admissibility conditions. Write \(D=a+s-2,\ \delta=a-s-2\). Set \(b_0=a\) or \(a+1\), matching the parity of \(b\), and \(c_0=b_0+s\). Let \(J\in\{1,2,3,4\}\) be the unique residue for which
\[
q_0=\frac{a(b_0+c_0-a+2)+J}{4}\in\mathbb Z.
\]
Choose balanced nonnegative owner counts \(n_i\in\{\lfloor q_0/a\rfloor,\lceil q_0/a\rceil\}\) with sum \(q_0\); define
\[
U=\sum_{i=1}^{a}\max(0,(b_0-n_i)(c_0-n_i)-q_0+n_i).
\]
Then the critical genuine tangent span is full whenever
\[
b-b_0\ \ge\ 2\left\lceil U/\min(J,2)\right\rceil,\qquad J(2b+D)\ge aD\delta.
\]
In particular the single bound \(b\ge \lceil 2a^3/3+6a^2\rceil\) suffices for every \(a\ge4\) and gap \(s\). There is no hypothesis on the old actual corank and no table of checked initial formats.

## Literal initial specialization

Give the \(n_i\) labels of group \(i\) first factor equal to the \(i\)-th coordinate vector. In slice \(i\), the second/third tangent arms of those marks annihilate all entries on the corresponding old second or third span, leaving a matrix of size \((b_0-n_i)\times(c_0-n_i)\). The original first-factor tangent arms of every other label impose its rank-one evaluation in that quotient. The \(q_0-n_i\) evaluations are generically independent until the quotient dimension is reached: for any fixed own factors specialize the other projected factors to distinct basis pairs up to the desired rank. The conditions for the \(a\) slices are finitely many nonempty opens on one irreducible label space, so they hold simultaneously. This proves the actual generic old corank is at most \(U\); equality is only used for the stated specialization, not for generic old points.

## Iteration and the simpler uniform bound

Let \(q(b)=[a(b+c-a+2)+J]/4\). The lifted budget is \(q(b+2)=q(b)+a\) with unchanged \(J\). Apply [the literal Möbius descent](MOBIUS.md) once per two-width step. Until the conormal is zero, it decreases by at least \(\min(J,2)\), truncated at zero. The first displayed hypothesis thus ensures full span at budget \(q(b)\). The identity
\[
\frac{abc}{a+b+c-2}=\frac{a(b+c-a+2)}4+\frac{aD\delta}{4(2b+D)}
\]
and the fact \(q(b)\) is the least integer strictly above the first summand show \(q(b)=R\) exactly under the second displayed inequality.

For the uniform bound, \(c_0\in[a,2a]\), \(q_0\ge a(c_0+2)/4\), \(n_i\ge c_0/4-1/2\), \(b_0\le a+1\), and \(0\le n_i\le b_0-1\) (indeed \(q_0/a\le (c_0+3)/4+1/a\)). The function \((b_0-n)(c_0-n)+n-q_0\) is decreasing up to \(b_0-1\). Substituting those bounds gives
\[
 (b_0-n_i)(c_0-n_i)+n_i-q_0\le
 \frac{ac_0}{2}-\frac{3c_0^2}{16}+\frac{5c_0}{4}+\frac14
 \le \frac{a^2}{3}+\frac{5a}{2}+\frac14.
\]
The leading quadratic has maximum \(a^2/3\) at \(c_0=4a/3\). The right side is positive also when the original term was negative, giving \(U\le a^3/3+(5/2)a^2+a/4\). Now \(b_0+2\lceil U/\min(J,2)\rceil\le 2a^3/3+6a^2\) for \(a\ge4\), and \(aD\delta\le a(a-2)^2\) proves the other inequality as well.

## Official grid

Take the matrix with rows indexed by tensor coordinates and columns indexed by all actual first derivatives of \(\sum_i x_i\otimes y_i\otimes z_i\). Its entries have degree at most two in the literal input coordinates. If the matrix is generically full row rank across the format, some \(abc\)-square minor is a nonzero polynomial of degree at most \(2abc\) (including in each variable separately). A polynomial of coordinatewise degree at most \(d\) vanishing on \(\{0,\ldots,d\}^N\) is zero: fix all other variables, use the univariate root bound, and induct on \(N\) for the coefficient polynomials. With \(d=2abc\), this gives the *bounded* integer grid in the official H3 statement, not just a witness somewhere on the infinite lattice.

The proof closes all actual obstruction ranks in the displayed short-third region. It does not close moderate widths outside prior theorems, or \(c>L\).

## Stronger no-seed cutoff by two-dimensional first-axis blocks

The uniform sufficient cutoff can in fact be replaced by \(\lceil a^3/2-a^2\rceil\), without using an archived full-rank format. Split the initial first factor into blocks of sizes \(g=2\), with a last block \(g=1\) if needed. Distribute \(q_0\) labels among the blocks with owner count \(h\) satisfying \(|h-gq_0/a|<1\) (integer values stay fixed; round up the requisite number of nonintegers). All these counts obey \(h\le b_0\le c_0\): \(2q_0/a\le b_0-\tfrac12+J/(2a)\le b_0\).

For a 2-plane choose owner second and third coordinates at matching distinct basis vectors, and distinct first-factor lines \(x_i\) in the plane. The literal owner tangent annihilator is zero in cells whose two indices are both owned: a diagonal is filled by an A-arm and an off-diagonal by the two distinct first-factor directions. The unowned rectangle has two free coordinates per cell; the strips with a single owned index have one coordinate per cell along the annihilating line of the relevant \(x_i\). Thus the exact remaining dimension is \(D=2b_0c_0-h(b_0+c_0)\). External labels give two evaluations each on this block. Fill the free rectangle by distinct coordinate-pair tests, then pair the owners disjointly within each strip row or column. In the column strip use the sum of the two owner second vectors as the test's second factor, and the fixed column as third factor; in the row strip use the dual choice. Distinct annihilating lines give two independent tested coordinates per such rank-one test, disjoint across the chosen cells. If \(h\) is odd, each unowned row or column has one leftover. For \(h\ge3\) choose its leftover owner color alternately 1 and 2 within each strip family. Two leftover cells with different colors in different unowned columns can be tested together using the sum of their second unit vectors and the sum of their third unit vectors: the cross terms are already-filled cells, and the two annihilating lines are distinct. The corresponding row-strip statement is the transpose. When both families have an orphan, choose their last colors distinct; the cross terms are the already-filled unowned rectangle and owned block. A single final leftover uses one mark and gives one independent last condition. Thus the rank of the external evaluations is exactly the lesser of the quotient dimension and twice the external label count for \(h=0\), even \(h\), or odd \(h\ge3\). For \(h=1\) retain the unpaired bound \(b_0+c_0-2\). A one-dimensional block instead has the exact single-slice estimate above; its owner-overlap loss relative to the signed ideal count is \(h(h-1)\). As before, all rank conditions are nonempty opens in one irreducible parameter space of the labels with specified first-factor blocks, hence hold simultaneously.

For either block the signed residual before losses is \(\psi_g=g(b_0c_0-q_0)-h(b_0+c_0-2)\). The actual residual is at most \(\max(0,\psi_g)\) plus the pairing loss for a pair and plus \(h(h-1)\) for a singleton. Write \(W=b_0+c_0-2\), \(D_0=ab_0c_0-q_0(a+b_0+c_0-2)\), and \(\Theta=D_0/a\), so
\[
\psi_g=g\Theta+(gq_0/a-h)W,\qquad
\Theta\le\frac{(a-2)^2-(c_0-b_0)^2}{4}
\le M:=a^2/4-a+3/4.
\]
For \(a\ge15\), \(W\le3a-3\le M\). Since \(|gq_0/a-h|<1\), \(gM+(gq_0/a-h)W\) is nonnegative. Consequently the sum of the positive parts is at most \(aM\), using cancellation of the rounding errors. In a pair (h\ge c_0/2+(b_0-a)/2\ge3) at (a\ge15), so there is no pairing loss. The singleton, present only for odd \(a\), has \(h\le(a+1)/2\). Thus
\[
 \nu_0\le aM+
 {\bf1}_{a\ {\rm odd}}\frac{a^2-1}{4},\qquad
 b_0+2\nu_0\le a^3/2-a^2\quad(a\ge15).
\]
For \(4\le a\le14\), the same exact block bound \(\sum_g(\max(0,\psi_g)+\text{loss})\) is checked by 132 *integer arithmetic* substitutions in verify_arithmetic.py. Each verifies that the initial width plus twice the number of required steps lies below \(\lceil a^3/2-a^2\rceil\). This uses no rank computation at small \(a\). Only the count-one pair retains its stated pairing loss. Finally \(aD\delta\le a((a-2)^2-1)\le a^3-2a^2\le2b\) implies the critical arithmetic gate at the stated cutoff.
