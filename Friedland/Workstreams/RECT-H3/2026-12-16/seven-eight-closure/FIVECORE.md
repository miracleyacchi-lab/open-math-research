# Five row images from six rows and a seven-row application

**M+C.** For every integer $B\ge1$ and every $2B\le H\le3B$, the quotient of $\mathbb C^6\otimes\mathbb C^B$ by $6B-H$ independent actual rank-one products realizes a general ordered list of five $B$-plane images of the first five rows, up to common quotient coordinates.

**Application.** In strict rectangular H3, every
$$
                  a=7,\qquad b\ge65,\qquad E/b\le4-\sqrt2
$$
has full genuine critical tangent rank and the bounded integer-grid witness. The core statement is independent of this width restriction. The finite computations below are ten fixed auxiliary matrices and do not sample the parameter range.

Use POLES.md §§1–2 for the differential argument, and SECOND.md and HIGHER.md for the reserve, movement and earlier regions. We spell out the exact matrix tests and all changes of parameters.

## 1. A finite list of block types for all core widths

Take the following types, given by (number of columns, dimension of quotient):
$$
                       A=(1,2),\quad B'=(2,5),\quad C=(1,3).
$$
For $H\le5B/2$ use $B-2(H-2B)$ copies of $A$ and $H-2B$ of $B'$. For $H\ge5B/2$ use $3B-H$ copies of $B'$ and $2H-5B$ of $C$. These nonnegative counts give exactly $(B,H)$; no mixture needs types $A,C$ together.

In each type $(n,q)$ take $6n-q$ independent products supported on the $n$ columns. Use the sum of the separate quotients. The criterion from POLES §1 with six rows and five selected says that the six-row quotient has surjective differential to the five images if the following system has only zero covectors. For each ordered pair of blocks, let $x_\nu\otimes y_\nu$ be the source products in $\mathbb C^6\otimes\mathbb C^n$, and $F:\mathbb C^6\otimes\mathbb C^m\to\mathbb C^h$ the quotient on the target $(m,h)$. The unknowns are $\beta_\nu\in(\mathbb C^h)^*$. Impose
$$
\begin{split}
 \beta_\nu F(x_\nu\otimes e_v)&=0 &&(1\le v\le m),\\
 \sum_\nu x_{\nu,6} y_{\nu,u}\beta_\nu&=0 &&(1\le u\le n),\\
 \sum_\nu x_{\nu,i} y_{\nu,u}\beta_\nu F(e_i\otimes e_v)&=0
                  &&(1\le i\le5,\ 1\le u\le n,\ 1\le v\le m).
\end{split}
$$
For the same block additionally impose $\beta_\nu F(e_i\otimes y_\nu)=0$ for all six $i$. As in POLES, these are respectively second-variable singularity, the unselected row, the five selected rows, and first-variable singularity on a diagonal. They split over ordered pairs; there are no extra conditions needed for sufficiency.

Exact ranks from fivecore.py are as follows, giving full column rank in every case:
$$
\begin{array}{c|rrr}
 &A&B'&C\\ \hline
 \text{same block} &8&35&9\\
 \text{source } A\text{ to different block}&8&20&-\\
 \text{source } B'\text{ to different block}&14&35&21\\
 \text{source } C\text{ to different block}&-&15&9
\end{array}
$$
The replay checks independent radial rows and the target's five row injections as well. Its integer product factors and pivot reductions modulo 1009 give the characteristic-zero tests, since each radial matrix has full row rank and the chosen quotient basis lifts over the localization at 1009. For different blocks of the same type the data are independently specified, while on the diagonal the source and target are the same. Each test is a nonempty open condition on the indicated groups. For each fixed $B,H$ all such opens intersect in the irreducible parameter space of ordered factors. Thus the differential is onto and the core dominance follows for every width.

## 2. The seven-row format

By SECOND assume $a=7$, $b\ge65$, $2b<E\le(4-\sqrt2)b$ and $c>L=b+5$. Use the reserve of SECOND §§2–3 and HIGHER §3 with
$$
               k=5,\quad B=b-5,\quad t=10,\quad p_0=6 .
$$
Now $2B<E'=E-10\le3B$. Instead of the intermediate rows of HIGHER, take the six-row core just proved. Here $t=p_0+k-1$ and $p_0k-k\ge t$. The seventh row is a spare. There are $(7-1)5-10=20$ non-marked scalar kernel products. Each uses three private slots since the first three general $B$-planes of the core span $V'$; $60\le B$. The simultaneous slot prescription by the leading coefficient and the independent kernel basis are as in HIGHER. This proves full joint-record dominance.

Write $z=E/b$, $Q=E/L=1+u$, $U=L/(c-L)$. Then
$$
 .87<u<1.586,\qquad U<\frac{z+1/b}{7-2z-2/b}<1.45 .
$$
Use the charged scalar notation $C_1,C_2,C_3,\eta,x=w/L$ of HIGHER. Here $\eta k\ge5\cdot57/61$.

For $u\le1.1$ we have $z\le2.1(1+5/65)$ and $U<.94$. Hence $C_1<4.1$, $C_2<2.1+1.94/.87<4.34$ and $C_3<1+1.1(1.94)+1/.87<4.29$, a contradiction.

For $u\ge1.1$, convexity on $[1.1,1.586]$ with $U=1.45$ gives $C_1<4.22$ and $C_2<4.34$. In the large case $x\le9/(b+5)\le9/70$. Relative to the bound at $x=0$, HIGHER (4) increases by at most $u x/(1-x)\le1.586\cdot9/61$. Thus $\eta k<4.34+1.586\cdot9/61<5\cdot57/61$, impossible. In the small case use HIGHER (2), since $\lceil E/(b-1)\rceil\le3$. We have
$$
 z+1+\frac{z}{7-2z}\le5,\qquad
 U-\frac{z}{7-2z}<
 \frac{7}{(7-2z-2/b)(7-2z)b}<\frac{2.2}{b},\qquad
 z-Q=\frac{5z}{b+5}>\frac9b .
$$
The first inequality is exactly $2z^2-16z+28\ge0$ for this range. Therefore $\max(C_1,Q+1+U)<5$, contradicting (2) as well. A literal nonzero maximal tangent minor of degree at most $2abc$ yields the required integer witness by interpolation.

**O.** The seven-row region above $E/b=4-\sqrt2$ is not exhausted by this construction. Neither the bounded auxiliary checks nor the scalar inequalities are claimed to establish all H3 formats.

