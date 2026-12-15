# Split Fourier bands: quadratic width and exact block packing

**M.** For strict H3 with \(a\ge5\), put \(d=b-1-\eta\),
\(0\le\eta\le a-5\), \(\alpha=a+\eta-1\), \(p=\lfloor(\alpha-1)/2\rfloor\),
\(J=a+1\), \(h=r-c\), \(e_{\rm tot}=2c-r\), and
\(\sigma=rL-cE\). Assume \(b\ge\alpha(p+3)\).
In the mixed Fourier model of [FOURIER_STRIP](FOURIER_STRIP.md),
a sufficient **exact** packing condition is the existence of integers
\[
  0\le e_i\le p,\quad \sum_{i=1}^J e_i=e_{\rm tot},\qquad
  \sum_{i=1}^J\left\lceil\frac{(b-1)e_i}{\alpha}\right\rceil\le h.
 \tag{A}
\]
Then the original critical tangent sum spans and gives the integer witness.
In particular (A) follows if
\[
 \sigma-\eta e_{\rm tot}\ \ge\ (\alpha-1)J ,
 \tag{B}
\]
or if \(\alpha\mid b-1\) and \(\sigma\ge\eta e_{\rm tot}\).

**Consequently, for every \(a\ge5\) and \(b\ge a^2\) with
\(b\equiv1\bmod(a-1)\), all admissible \(c\) with \(d=b-1\)
are proved, with no parity or slack restriction.**
In particular \(b=a^2\) is an infinite quadratic-width ray, below
the generic cubic size gate in FOURIER_STRIP. This does not assert
arbitrary \(b,c\) at quadratic width.

## Integer budgets

The critical arithmetic of FOURIER_STRIP gives
\(0\le e_{\rm tot}<\alpha(a-2)/2\), and \(Jp\ge e_{\rm tot}\):
indeed \(p\ge(\alpha-2)/2\), and
\(3\alpha-2(a+1)\ge0\).
For each chosen \(e_i\), let \(h_i\) range from
\(\lceil(b-1)e_i/\alpha\rceil\) to
\(\lfloor(b-1-e_i)/2\rfloor\).
These intervals are nonempty because \(2e_i\le\alpha-1\) and
\(b/\alpha\ge p+3\); explicitly
\(2\lceil(b-1)e_i/\alpha\rceil+e_i
 \le b-1-(b-1)/\alpha+2+p\),
and integrality (or rounding the strict bound) gives at most \(b-1\).
The sum of upper endpoints is sufficient since the largest
parity-compatible \(n_i=2h_i+e_i\) is at least \(b-2\), and
\(J(b-2)\ge r\). Hence choose \(h_i\) summing to \(h\), with
\(n_i=2h_i+e_i,\ u_i=h_i+e_i\), so
\(\sum n_i=r,\sum u_i=c\).
If \(e_i=0\), zero blocks may be omitted and nonzero blocks
are the already proved zero-band case.
When \(e_i>0\) the lower bound ensures \(h_i\ge e_i\)
and \(u_i\ge e_i+1\). The exact identity
\[
 \alpha h-(b-1)e_{\rm tot}=\sigma-\eta e_{\rm tot}
\]
follows from \(\alpha=2L-E\) and the formulas for \(E,L\).
It proves (B) by bounding each ceiling's numerator waste by
\(\alpha-1\); when divisible there is no ceiling waste.
For \(d=b-1\) we have \(\alpha=a-1,\ \eta=0\) and
\(a^2\ge\alpha(p+3)\), giving the stated consequence.

## Pack the actual normalized graph without wasting ordinary bins

Fix a nonzero-band block and omit its index.
In the normalized Fourier test all outside columns carry \(e\)
independent coefficients; owned columns carry \(e-1\), with
their omitted bottom coefficient determined by their root zero.
The total item length is \(be-n\). There are \(q\) true mixed
rows and \(G-q\) ordinary quotient rows, \(G=a-4\). Their
equations and variables are exactly those of FOURIER_STRIP.
One mixed row is the anchor for the low \(e\) coefficients of
\(R(Y_*)\); reserve those coefficients.

Choose one outside band and place it **first** in the anchor
row at exponents \(e,\ldots,2e-1\).
There is an outside column since \(n\le b-1\); its band has
no omitted or spilling coefficient. This first placement
is why the anchor can start at \(e\), not \(e+1\).
Greedily pack whole remaining bands into the \(q-1\) other mixed
rows, each of capacity \(n-1\) (exponents 1 through \(n-1\)).
Any such bin closed with items remaining wastes at most \(e-1\).
Join the remaining anchor slots and the \(G-q\) ordinary rows
in one ordered strip; an ordinary row has \(h\) slots
\(u,\ldots,n-1\). Use consecutive packing, allowing a band
to cross between rows. None crosses more than one boundary
since \(h\ge e\), the anchor is first, and it already holds
a whole band. Counting the anchor's first band as consumed,
the effective total capacity, including greedy waste, is at least
\[
 (n-e)+(q-1)(n-1)+(G-q)h-(q-1)(e-1)
          =(G+q)h=(\alpha-2)h
          \ \ge\ be-n .
\]
The last inequality is exactly \((b-1)e\le\alpha h\).
If there are no ordinary rows, the remaining strip is just
the anchor and no crossing is needed.

## Exact interpretation of a split band

At the Fourier limit powers of a selected node are read
modulo \(n\). An ordinary row tests exponents \(u,\ldots,n-1\).
If a band is split between successive rows, shift its prefix
to the last slots of the first row; the unneeded suffix
wraps to exponents \(0,\ldots,e-2<u\).
Shift the suffix to the first slots of the second ordinary row;
its unneeded lower coefficients then fall below \(u\),
but not below zero since \(u\ge e+1\). This works also for an
owned band using its \(e-1\) independent coefficients, whose
omitted bottom coefficient can spill only one slot to the left
of the full band's start. In the suffix's row that coefficient
lies below \(u\). All shifts are actual independently permitted
multipliers of \(Q_{2j}(t_i)\) obtained via the row maps in
FOURIER_STRIP. Cyclic wrap is used here only in the limiting
Fourier test, where interpolation modulo \(z^n-1\) is exact.

Solve the ordinary rows first in reverse strip order.
Inside any tested slot, extra contributions can come only
from an owned band's bottom coefficient spilling from the
band that starts one slot later. All that band's independent
coefficients have already been solved by reverse order
(including a split suffix in a later row), so the spill vanishes.
A prefix belonging to the anchor has no visible ordinary
row terms, except the intended suffix slots for the one split
column. Thus the ordinary rows are solved without knowing \(R_B\).

Now any anchor prefix which wrapped an unneeded suffix into
low exponents has that suffix already zero from the ordinary
rows. No other contaminant reaches exponents \(0,\ldots,e-1\):
the first anchor band is the deliberately chosen whole outside
band, and other bottom coefficients spill at most one slot left.
The first \(e\) anchor tests therefore kill \(R_B\) exactly as
before. Recover all anchor bands by reverse order, then the
whole bands in the other mixed rows; their right-hand sides are
zero since \(R\) is zero. This proves injectivity at the
normalized limiting test. The continuous parameterization of
the retained owned constraint, actual mixed rows, and
spectral-open argument from FOURIER_STRIP transfer it to
genuine marks. Finally assemble the blocks on the critical
Gale rows and apply the same actual minor/grid bridge.
