# A full high-normal strip at wide widths

**M.** In strict rectangular H3, for every \(a\ge5,\ b\ge10a^3\),
all admissible \(c\) with
\[
              b-a+4\le d=E-L\le b-1
\]
have full actual tangent rank. There is no parity condition on
\(a,b,c\) and no positive slack condition. At \(d=b-1\) alone,
\(b\ge a^3\) is sufficient even without the stronger
quadratic-width packing in SPLIT_BANDS. The proof extends the
normalized one-mixed-row model of [ALL_WIDE](ALL_WIDE.md), with \(E=2b+a-3\) for every \(a\).

## Parameters and integer block budgets

Write \(d=b-1-\eta,\ 0\le\eta\le a-5\), put
\[
 G=a-4,\quad q=\eta+1\le G,\quad \alpha=G+q+2=a+\eta-1,
 \quad E=2b+a-3-\eta,\quad r=(a-2)b-a+3+\eta .
\]
Thus \(2L-E=\alpha\).
Let \(e_{\rm tot}=2c-r\). The exact critical inequalities
\((r-1)L/(E+1)<c\le rL/E\) give
\(e_{\rm tot}+1>(r-1)(\alpha-1)/(E+1)>0\) and
\(e_{\rm tot}\le r\alpha/E<\alpha(a-2)/2\).
Therefore \(0\le e_{\rm tot}\le \alpha(a-2)/2-1/2\);
when \(\eta=0\) the product is even and the last gap is at least one.

Take \(J=a+1\), \(p=\lfloor(\alpha-1)/2\rfloor\), and choose
\(0\le e_i\le p\) summing to \(e_{\rm tot}\).
There is enough capacity since \(p\ge(\alpha-2)/2\) and
\(3\alpha-2(a+1)\ge0\). Choose \(n_i\) with parity \(e_i\),
lower bound \(2be_i/\alpha+3e_i+2\), and upper bound \(b-1\).
These intervals are nonempty after rounding by \(b/\alpha>3p+5\).
Their upper endpoints sum to at least \(J(b-2)\ge r\); the
sum of rounded lower endpoints is at most
\[
       \frac{2b}{\alpha}e_{\rm tot}+3e_{\rm tot}+4J
       \le (a-2)b-\frac b\alpha+3e_{\rm tot}+4J \le r.
\]
For the last inequality use \(b/\alpha\ge5a^2\) and
\(3e_{\rm tot}+4J+a-3-\eta<3a^2+5a+1\).
If \(\eta=0,\ b\ge a^3\), the gap at least one gives
the stronger subtractive term \(2b/(a-1)\); then use
\(3e_{\rm tot}+4J+a-3\le \tfrac32a^2+\tfrac12a+1<2a^2\).
The parity of the desired sum is correct, so choose \(\sum n_i=r\).
Set \(u_i=(n_i+e_i)/2,\ h_i=n_i-u_i\), giving
\(\sum u_i=c,\ \sum h_i=r-c\). Positive blocks have \(e_i<u_i<n_i<b\).

## Actual graph with \(q\) mixed rows and its normalized variables

Use exactly the pairs of ALL_WIDE with the following change.
Keep the same \(F\) of dimension two, supported on two indicator
groups A and B, with \(u\) of the selected nodes owned by A.
Use \(q\) mixed rows of the form
\(H_l=-R-Q_2 M_l+c_l\beta\), each from \(b-1\) eigenpairs
and one mixed pair \((e_l+e_2,Y_l)\), instead of one such row.
The other \(G-q\) rows have \(b-1\) ordinary eigenpairs
with \(H_l=-Q_2 M_l+c_l\beta\).
The total pair count is
\(b+(b-2)+G(b-1)+q=r\).
The \(q\) extra equations determine
\(c_l=R(Y_l)-Q_2(g_l)\), \(Y_l=(I-M_l)^{-1}g_l\), \(\beta(g_l)=1\).
Thus the free entries are \(R\in F\), \(Q_1,Q_2\in B^*\),
and the \(G-q\) ordinary scalars, totaling \(E=2+2b+G-q\).
Each true mixed normal equation is
\[
                Q_2(g_l+M_l y_i)=R(Y_l)
\]
at every selected label \(i\). The actual base pair equations,
fixed count, and spectral openness are identical to the derivation
in ALL_WIDE, independently for each row.

For generic distinct selected nodes with distinct \(u\)-th powers,
use the same polynomial division and retain the same necessary
owned-column condition \(Q_{2j}(t_j)=0\) as ALL_WIDE.
This uses no mixed-row hypothesis. At the normalized Fourier
limit there are \(b-n\) polynomials \(S_j\) of dimension \(e\)
outside, and \(n\) of dimension \(e-1\) at owned columns;
\(Q_{2j}(z)=z^{u-e}S_j(z)\), with \(S_j(t_j)=0\) at owned columns.
Also \(R_A=0\) and \(R_B=p_B T\), \(\deg T<e\).
As in ALL_WIDE, the retained normalized equations have an
explicit constant-rank extension to the limit, so there is no
rank assertion about the possibly degenerate original normals
at coincident \(u\)-th powers. If \(e=0\) all remaining
normalized variables vanish already.

## Old greedy packing in the enlarged mixed model

Fix a positive \(e=e_i\) and omit the index. Choose one
anchor mixed row whose first \(e\) low coefficients recover
\(R_B\), using \(\beta_B(Y_l)\ne0\) and \(p_B(0)\ne0\).
Pack outside and owned items of lengths \(e\) and \(e-1\)
respectively. Reserve the first \(e+1\) slots of the anchor,
the first one of each of the other \(q-1\) literal mixed
rows, and use the \(h\) quotient slots of each ordinary row.
Total capacity is \(q(n-1)-e+(G-q)h\). It suffices that
\(be-n\le q(n-1)-e+(G-q)h-G(e-1)\) by sequential greedy
packing; each closed bin wastes at most \(e-1\).
This inequality is exactly
\(2be\le\alpha n-(3G-q+2)e+2G-2q\), which follows from
\(n\ge 2be/\alpha+3e+2\).
Use each graph row's consecutive local bands, shifting an
owned bottom coefficient one position to the left.
First extract \(R=0\) at the anchor, then kill the bands
in reverse order separately in each row.

For each mixed row its multipliers lift to an actual map \(M_l\)
and can coexist with \(\beta_B(Y_l)=1\), by the same independent
column and invertible-completion argument of ALL_WIDE, since
\(n<b\). That existence argument applies to all the mixed rows
independently. Impose their spectral opens and go to nearby
genuine nodes. The same full-rank normalized minor proves
injectivity of each actual block. Their disjoint assembly
uses exactly \(r-c\) rows on \(r\) labels and the standard
Gale correspondence gives the original tangent conclusion,
followed by integer-grid interpolation. No dimension outside
the displayed strip follows from this argument alone.
