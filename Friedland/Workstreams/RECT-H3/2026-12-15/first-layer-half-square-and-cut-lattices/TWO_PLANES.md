# No contact two-planes of span at most four at deficient third support

**M.** In the small-plane paper's region $a\ge5,\ b\ge300a,\ 1\le d\le L-3,\ p<c$, assume $m=2$. Then $H\ge5$. This extends (P) by using long selections before compression and exploiting the available deficit. Use the same sources as the plane and line papers.

Write $D=d/L$. We already have $H\ge2$; $H=2$ would give a common tangent, excluded as in the line paper. If $H=3,4$ the movement test gives
$$
 H-2< 2cD/(c-L).
$$
Here $(r-c)m-\nu-\sigma<2cD$ by rounding. Consequently $D>.31$ when $H=3$ and $D>.51$ when $H=4$: respectively $D\le .31$ gives $c/L>2.79$, and $D\le.51$ gives $c/L>2.28$.

## Two auxiliary observations

The outside coefficient exclusion of the plane paper for $e\le7$ also holds with $r-t$ outside marks for any $0\le t\le7$; replacing the number of omitted labels by at most $\max(a,7)$ preserves all its displayed estimates. It implies that for a permutation-equivariant full-rank list of coefficient rows of rank $\rho\le7$ on the $r$ marks (generic in an irreducible symmetric family), the differential of the auxiliary sum in DUAL_SUBMERSION.md is surjective. Indeed otherwise choose a general nonzero annihilator on its constant-rank kernel bundle; its map $F$ sends the coefficient columns into the respective $K_i$ while taking values in $W$ by the radial variations. Some value is nonzero since the columns span, hence all are nonzero by symmetry. The span of the values has dimension at most seven, which is impossible. This is a test for the equivariant family, not an assertion about every tuple.

For $D\le.58$ the outside coefficient exclusion strengthens to $e\le10$. Indeed $ab-R\le1.59b$ for $R=r-t$, $t\le7$. In (*) use $f\le9$, $f(e-f)\le25$, $M\le a(a-1)/2$. For $a\ge7$ the former lower bound $.99\{a(a-1)/2-1\}-1.2$ exceeds $1.59(9)+25/300+.015a$. For $a=5,6$ use $R\ge\binom{a+9}{10}$ to obtain $z=0$ by interpolation. Also $(a-2)(b+2)\le R$, so $k'\ge a-1$ and we can take $M=a(a-1)/2$. The lower bound $.99M$ now exceeds $1.59f+25/300+.015a$ for $a=6$ or $f\le6$. For $a=5,f\ge7$, the lex shadow list of the plane paper extends by $24,25,28$ for $e=8,9,10$, still subadditive. Thus $ae-h_0\le22$ while $Rf\ge3.41(7)b>22b+50^2/4$, impossible.

## Long two-plane selections

We claim that at any seven labels the lifted $J_i$ are jointly independent modulo the seven radials. Write $L_i'$ for the three-plane consisting of the lifts and the own radial. These planes have direct sum at every $a$ labels by the second-projection argument of the plane paper, since $2\le b-a$. Suppose the first failure is at $k\le7$; then $k>a$. Let $d_j$ be successive increments in the dimension of sums, uniform by symmetry. They are nonincreasing, and positive through $k+2$ since the entire sum contains the $r$ radials. For any $j\le k+2$, the intersection of an outside plane with a sum of $j-1$ others consists entirely of pure second velocities, possibly with radial terms: a vector with nonzero first velocity would put its own second mark in the row span of that fixed sum by contraction. By symmetry that span would then contain every outside second mark, impossible since its dimension is at most $3(j-1)<b$. The radial line itself is excluded by the same argument.

Choose $l=k$ if $d_k=d_{k+1}$ and $l=k+1$ otherwise. Then $d_l=d_{l+1}=3-\delta$, with $\delta=1$ or $2$. At each $i$ the intersection with the span of any $l-1$ others is a fixed $\delta$-plane $x_i\otimes V_i$: exchanging one selected label does not change it, by intersecting instead with the union span having the same intersection dimension. These planes are equivariant. Put $V=\sum V_i$, $\rho=\dim V$, $D_0=\sum x_i\otimes V_i$, $h_0=\dim D_0$. Any relation among $l$ original planes uses vectors only in these smaller planes, since each component lies in the span of the others. In particular every $x_i\otimes V_i$ lies in the sum of any $l-1$ others of the smaller planes. It follows that $h_0\le\delta(l-1)$.

Conversely $h_0\ge\delta(a-1)+\rho$: use $a-1$ independent first marks and contract by a first covector killing them; the remaining second spaces span $V$ by symmetry, since $\rho\le h_0\le14$ and at most $\rho$ labels are needed to span it. Thus $\rho\le\delta(l-a)\le6$. Since $D_0$ maps into the $H$-space $\sum J_i$ in the radial quotient and $H\le4\le\delta(a-1)$, we have
$$
 \dim\{\mathcal R\cap(\mathbb C^a\otimes V)\}\ge h_0-H\ge\rho.
$$
Exactly the Grassmann coefficient-plane calculation of the pure-lift argument of the line paper now applies, using the symmetric auxiliary submersion above for $\rho\le6$. It would give $E\le b+(a-2)\rho$, impossible as $D>.31$ and $b\ge300a$. This proves the claimed independence.

## Finish

In the plane compression take seven selected labels, with all fourteen generators. Their projected span $H_0$ is at most $H$. Keep a basis plus $e_0$ further generators, with $e_0=10$ if $D\le.58$, and $e_0=7$ otherwise; there are enough since $H\le4$. The inequality $e_0s>H w$ follows from $s\ge d-(H-2)$, $w\le L-2$, and respectively $D>.31$ for $H=3$, $D>.51$ for $H=4$, or $D>.58$ for $e_0=7$. Thus the exact radial kernel and selected independence force a forbidden outside coefficient list of rank at most $e_0$. This proves the assertion. The larger spans $H\ge5$ at $m=2$ remain open by this test.
