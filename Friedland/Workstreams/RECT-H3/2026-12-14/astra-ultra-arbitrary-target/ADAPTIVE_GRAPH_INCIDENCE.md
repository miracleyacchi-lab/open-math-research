# RECT-H3: ordinary donor subsets, axis choice, and the all-axis splitting obstruction

**Paper proof plus one exact modular certificate.** The [registered H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3) is for all $4\le A\le B<C<(A-1)(B-1)$. We prove sufficient inequalities for arbitrary permutations and, in particular, **the whole family**
\[
 (A,B,C)=(30j+2,30j+4,40j+6),\qquad j\ge1,
\]
for which no nontrivial disjoint arithmetic split works on any axis. We also give families with unbounded residual-to-group-size ratio. This is not the full H3 theorem or a Lean verification.

## 1. Setup and precise criterion

Use the [multi-collision construction, §§1–5](https://github.com/miracleyacchi-lab/open-math-research/blob/8c90f442e01f04626716a235d2b2e1dad5826a9b/Friedland/Workstreams/SHARED-GEOMETRY/2026-12-14/astra-ultra-integrated/RECT_H3_MULTI_COLLISION.md), hereafter MC. We justify the altered hypotheses explicitly. Permute the dimensions to $(a,b,c)$ with $a\le b$, but **not necessarily** $b\le c$. Write
\[
 L=a+b-2,\quad n=\lceil abc/(L+c)\rceil=kc+y,\quad 0\le y<c,\quad d=ab-n-kL.
\]
Then $cd\le yL$, and $d>0$ implies $y>0,d<L$. The letters $d,r$ here denote a residual dimension and a minimum matrix rank, not the grid size or tensor rank.

Use MC's generic $n$ diagonal pairs, $c$ groups of $k$ each in a cycle, and $y$ outputs. For group $i$, $B_i$ consists of bilinear forms vanishing at all diagonals and killing both own spans. Its subspace $K_i$ kills the entire predecessor (donor) rectangle as well. The output test $E_h$ is the pair of contractions at the output pair, with codomain $V^{(h)}$ of dimension $L$ after the common diagonal equation. For $a\ge 2k+1$, imposing own spans, donor rectangle, and other diagonals in that order gives $\dim K_i=\max(0,d)$; the remaining generic product evaluations cut one dimension apiece until zero. In particular **$d\le0$ and $a\ge2k+1$, $k\ge1$ suffice**, directly by the owner and divided-difference limit in MC §5 with no secondary perturbation.

**Main criterion.** Assume $k\ge2$, $a\ge2k+1$, $0<d<L/2$, and write $P=\lfloor L/d\rfloor$, $x=L-Pd$. Choose integer $r$ with
\[
 P+1\le r\le a,\qquad (r-1)(a+b-r+1)\le n-k,\qquad
 \min(n-2k(P+1)-1,\ kL-4k^2+2k)\ge2L.                 \tag{1}
\]
If $x=0$ this suffices. Otherwise put
\[
 M=\left\lceil {x(d-x)\over L-2d}\right\rceil,\qquad I=k-2(M-1),
 \qquad T=\left\lceil{L-2k-d\over2}\right\rceil .
\]
Require $I\ge2$ and the following donor condition: in **every** $I$-subset of donor labels, for every two distinct active groups outside the donor and target and any nonzero forms in their $K$-spaces, at least $T$ unordered pairs are good (§2). A purely numerical sufficient condition for this is
\[
 1\le m\le k-1,\quad g=r-2m-1\ge m,\qquad
 \binom I2-\left\lfloor{(2d-2)(k-1)\over m}\right\rfloor\ge T .       \tag{2}
\]
A second sufficient condition, if $I\ge m$, is
\[
 mI-m(m+1)/2-(T-1)>2d-2,\qquad g\ge m\ge1.             \tag{3}
\]
Under the criterion H3 holds. The proof of the donor condition in §2 also works independently for $0<d<L$ when $d-kL+4k^2-k\le0$ and the rank inequality in (1) holds.

## 2. A linear bad-pair estimate

Remove the donor's $k$ diagonals, keeping all other points generic. For the two chosen groups the resulting spaces have dimension $k+d$ each: neither has this donor as its own group or predecessor. Their intersection is zero, since imposing both own annihilations and the remaining diagonals bounds it by
\[
 [(a-2k)(b-2k)-n+3k]_+=[d-kL+4k^2-k]_+.
\]
The space killing the remaining $n-k$ diagonals contains no nonzero matrix of rank less than $r$: the projective rank-at-most-$(r-1)$ locus has dimension $(r-1)(a+b-r+1)-1$, and each independent generic diagonal costs one incidence equation. Thus any two projective forms $F,G$ chosen from the two spaces generate a pencil of minimum nonzero rank $r$ or more. They vary in dimension $2(k+d)-2$.

For donor labels $(p_i,q_i)$ the required diagonal equations are $F(p_i,q_i)=G(p_i,q_i)=0$. A pair $i,j$ is **bad** if the two columns $(F(p_i,q_j),F(p_j,q_i))$ and $(G(p_i,q_j),G(p_j,q_i))$ are dependent, and good otherwise.

Fix the forms. In a specified subset of vertices, build an ordinary list greedily. A new vertex is exceptional if either its two row covectors are dependent modulo the rows of some at most $m$ earlier ordinary vertices, or the analogous column condition holds. Otherwise add it to the ordinary list. Consequently any at most $m+1$ ordinary vertices have all their row pairs independent and likewise their column pairs. Each exceptional vertex has a dependency witness in the final ordinary set, so we may count ordinary vertices first **in any order**, then exceptional vertices.

* An exceptional row dependency modulo a fixed span of dimension at most $2m$ costs at least $r-2m-1$ in $p_i$ by varying the projective pencil parameter. If the two rows themselves are independent the two diagonal equations still cost two in $q_i$. If the rows have rank one the cost is at least $(r-1)+1=r$; if both vanish it is at least $r$. The column case is symmetric. Thus each exceptional vertex costs at least $2+g$, $g=r-2m-1$ for $m\ge1$.
* For an ordinary vertex with $\ell$ earlier ordinary bad neighbors select $h=\min(m,\ell)$ of them. If for $s$ of these neighbors both $F(p_i,q_j),G(p_i,q_j)$ vanish, this costs $2s$ in $p_i$ by independence of the earlier column pairs. For every other selected neighbor, the bad determinant gives one nonzero linear condition on $q_i$ in that neighbor's row pair. These $h-s$ conditions and the two diagonal conditions are independent by the ordinary property. Cost is at least $2+h$.
* Each vertex outside the specified subset still costs two from the diagonals (the same rank-zero, rank-one and rank-two count).

After varying the forms, the projective dimension budget for generic donor points is therefore
\[
                  g e+\sum_{\rm ordinary}\min(m,\ell)\le2d-2,       \tag{4}
\]
where $e$ is the number of exceptional vertices. This holds for every ordering of the ordinary set. All classifications, witness subsets, supports of vanishing coefficients and edge sets here form finite stratifications; negative relative incidence dimension excludes the stratum for generic data. In particular this is uniform in the surviving forms, not a generic assertion about a fixed pair only.

For the full set, charge at most $k-1$ edges per exceptional vertex, and $\ell\le (k-1)\min(m,\ell)/m$ per ordinary vertex when $m\le k-1$. This proves (2) **with $m\le k-1$**. For a subset of size $I$, a complete bad graph on its $v$ ordinary vertices contributes
$F_m(v)=\sum_{i=0}^{v-1}\min(i,m)$; every missing edge lowers it by at most one. Since $g e+F_m(I-e)\ge F_m(I)$, (3) follows.

## 3. One output and the block repair

We recall why the rank argument in MC §2 works here. For $l\le P+1$ selected groups, freeze their owners and donors ($f\le2kl$ points) and one output. The $N=n-f-1$ free diagonals remain generic. Before these cuts each space $H_i$ has dimension $N+d$, and its image under the output contractions is the own-restricted space of dimension $L-2k$. Indeed the donor projections retain rank $k$ even after quotienting by own and output lines; other frozen diagonals impose independent scalar cuts with room by (1). Any two own-restricted images span the whole output. For distinct groups the intersection dimension of their $H$ spaces is at most $[N+d-kL+4k^2-2k]_+$ by retaining the two own conditions and all other frozen diagonals. Thus the sum of any two has dimension at least $N+ld$ by (1) and $ld\le L+d$.

For clarity, a system of $s\le r$ independent forms of minimum nonzero rank at least $r$ costs $s$ per free diagonal: where the rows have deficiency $j>0$, varying a projective dependence gives incidence dimension at most $a-r+s-1$ with fiber dimension $j-1$, so the first vector costs at least $j$ and the second $s-j$. Any surviving tuple is in the high-minimum-rank locus by (1). A minimal dependence on $s\ge2$ groups, absorbing coefficients into the forms, has projective parameter dimension at most $s(N+d)-(N+ld)-1$ and costs $(s-1)N$; hence impossible generically. An output-sum kernel on a support of $s\ge2$ then costs $L+sN$, giving projective dimension at most $sd-L-1$. A singleton costs $L-2k+N$, exceeding its projective dimension since $d\le L-2k$ by (1). This proves output rank $\min(ld,L)$.

Partition the $y$ outputs into blocks of $t=d$ and one possibly shorter final block. The capacities $\lfloor tL/d\rfloor$ sum to $\lfloor yL/d\rfloor\ge c$. Assign groups within capacity. In a block of $s$ groups use general third-coordinate weights on those groups. Every subset of at most $tP$ groups injects by assigning at most $P$ to each output and intersecting the resulting finite open conditions. Thus only $s=tP+w$, $1\le w\le tx/d<t$, needs repair. In particular $t\ge2$, and **even for $P=2$** each nonzero kernel tuple has support at least $tP+1\ge5$. Assigning $P+1$ groups to $w$ outputs and $P$ to the rest bounds the generic kernel dimension by $h_0\le w(d-x)$. The cokernel has dimension at least $h_0$. Moreover
\[
 {h_0\over s-2t}\le {w(d-x)\over t(P-2)+w}\le{x(d-x)\over L-2d}\le M.
\]

Here are the precise points where MC §§4–5 apply. Until $h_0$ elementary repairs have been used, fewer than $s-2t$ donors can have used $M$ matched pairs. In each remaining donor at least $I$ vertices are available. For a nonzero current kernel tuple take two nonzero components outside the donor and its target. The good pairs on the remaining vertices give at least $2T$ ordered free coordinates. The subspace of $B_i$ allowed these donor coordinates, zero on all other off-diagonals, has dimension at least $d+2T\ge L-2k$ and maps **onto the own-restricted output space** by the same donor projection and independent diagonal count. It need not have dimension $L$. This holds for every allowed subset by finiteness. Any $2t$ such spaces generate the combined outputs at general weights, by assigning two to each output.

Consequently a nonzero covector annihilating the current repair image in the cokernel cannot kill every available repair: on a good pair the two components generate both ordered entries, while $K_i$ already maps to zero modulo the original image. The donor-coordinate map on $B_i$ is onto since its kernel is $K_i$ of dimension $d$. Using a right inverse as in MC §4 thus gives one rank increase by a bordered minor, recording a disjoint pair for that donor. Iterate at most $h_0$ times. The exact matching realization in MC §5 now applies unchanged: each matched pair receives its own center with separation $\tau$, one velocity $\tau\mu$ at one endpoint, and all other pairwise divided differences vanish in the limit. The resulting first derivative on kernel to cokernel is injective; opening the parameters in order gives actual full tangent span. Each donor belongs to only one target, even across block boundaries. This proves the criterion.

A nonzero actual Jacobian minor of order $abc$ has degree at most $2abc$; repeated univariate interpolation supplies entries in $0,\ldots,2abc$. Undo the permutation. The factors are fixed **before** the arbitrary complex tensor, as required.

## 4. The all-axis arithmetic obstruction, resolved for this family

The [earlier obstruction](https://github.com/miracleyacchi-lab/open-math-research/blob/871b4c8bf58224b088656bca7b2ff11e1cb23e8d/Friedland/Research/2026-12-03/universal-square-batches/PROOF.md) takes $(30j+2,30j+4,40j+6)$ for $j\ge1$. These lie in H3, with $n=360j^2+90j+5$ and $n(A+B+C-2)-ABC=2$. For any grouped axis $c$, $c<L$, and $\gcd(L,ab-n)=1$ since it divides 2 while $ab-n$ is odd. Each disjoint block of width $u$ and $p$ owners would need $Lp-(ab-n)u\ge0$ by dimension. In a proper partition every such slack is positive, hence there are two blocks of slack one. Their widths coincide modulo $L$, hence coincide, so their owner counts coincide, contradicting odd $n$. This refutes a universal disjoint-splitting strategy, **not** the conjecture.

Instead group along the **shortest** axis:
\[
 a=30j+4,\ b=40j+6,\ c=30j+2,\ k=12j+2,\ y=6j+1,\quad
 L=70j+8,\ d=14j+3,\ P=4,\ x=14j-4.
\]
Here $M=\lceil 7(14j-4)/(42j+2)\rceil\le3$ and $T=16j+1$. For $j\ge2$ the two large lower bounds in (1) follow by substitution: the left expressions are $360j^2-30j-16$ and $(12j+2)(22j+2)$. For $j\ge3$ take $r=18$ since $17(70j-7)\le360j^2+78j+3=n-k$. Take $m=5$, $g=7$. Since $I\ge12j-2$, (3) follows from $44j-25>28j+4$.

For $j=2$ take $r=12$ ($11\cdot139\le1599$), $m=3$, $g=5$, $I=24$, $T=33$. Suppose there are at most 32 good pairs. By (4), at least $v=24-e\ge12$ vertices are ordinary. In a random order of the ordinary vertices, the expected truncated earlier degree for a vertex of bad degree $D$ is the mean of $\min(3,i)$ over $0\le i\le D$. This is at least $D/(v-1)$ times its value at $D=v-1$: condition on the number $i$ of preceding vertices and use $\min(3,h)\ge h\min(3,i)/i$ for $0\le h\le i$ when $i>0$. Thus the expected cost in (4) is at least
\[
 5(24-v)+(3v-6)\bigl(1-64/(v(v-1))\bigr).
\]
For $12\le v\le23$ this exceeds 60: it decreases there since the derivative is $-2+192(v^2-4v+2)/(v^2(v-1)^2)<0$, and at 23 it is $60+8/253$. If $v=24$, the bad graph has a four-clique (at least $244>24^2/3$ edges, by Turán's theorem). Order it first and keep adding vertices with at least three earlier bad neighbors. Stopping at $4\le h\le22$ would require $(24-h)(h-2)>32$ good edges. Thus at least 23 vertices are ordered, costing $3\cdot23-6=63>60$. Both alternatives contradict (4).

For $j=1$ use the accompanying integer modular certificate. For each of 32 groups with 14 labels, put its own and predecessor vectors first in independent bases. Removing own rows and columns and the donor rectangle leaves $(34-14)(46-14)-14^2=444$ scalar coordinates. The other 427 diagonals have an invertible leading block modulo 65521, leaving an explicitly computed 17-dimensional kernel. The checker verifies all original diagonal and annihilation equations after changing back. It stacks both output contractions at seven outputs with fixed common weights. A $544$-square retained submatrix has its inverse verified by multiplication. Its row-major little-endian uint16 SHA-256 is
**3e7a8a68d073441fc955a4a536aa062b15b4fa527f59a2f54ad6133fc5f8dce7**.
All pivots used are nonzero modulo the prime, so the same divisions lift over the rationals, and this nonzero minor proves injectivity there. No repair is needed; MC §5 with only the basic donor divided differences now proves full span over $\mathbb C$. Run the Python checker with NumPy, assertions enabled. This is the only finite-rank input to the family proof.

## 5. Clean largest-axis regions

Now use sorted $a\le b<c$ and $d>0$. Then $ab>k(L+c)$, so $a>2k$ and $L\ge6k-2$: for $S=a+b\le6k-1$, $ab/(L+c)\le S^2/(4(3S/2-1))<k$. For $k\ge64$ and $2L\le kd$, choose $r=\lfloor k/2\rfloor+1$, $m=\lfloor(r-3)/3\rfloor$. Indeed $n-k\ge kb$, $P+1\le r$, and $n-2k(P+1)-1\ge k(L+2)/2-(k+2)k-1\ge2L$. The other bound in (1) follows from $L\ge6k-2$. Twice the bad bound in (2) is less than $28d$, since $m\ge(k-9)/6$.

**Region A.** If additionally $d<L/2$, $64L\le k^2$ and $4x(d-x)\le k(L-2d)$, H3 follows. Indeed $I\ge k/2$, and $I(I-1)\ge k^2/4-k/2>14.5L>L+27d$.

For either sign let $u\ge2$, $k=600u$, $a=3k$, $b=(3k+1)u\pm12u$, $c=2b-3k+2-3u$. Then $a\le b<c<(a-1)(b-1)$, $L+c=5400u^2\pm36u$ and $ab-k(L+c)=1800u^2=:h$, so the quotient really is $k$ and $d=\lfloor Lh/(L+c)\rfloor$. We have $L=1800u^2+(1801\pm12)u-2$, $64L\le k^2$, and $|L-3d|<36u+3$ (strictly positive for the plus sign, strictly negative for the minus sign before taking the absolute value, since $36uL/(L+c)>3$). Hence $L/4<d<L/2$, $2L\le kd$ and $P$ is 3 or 2 respectively. For $P=3$, $x(d-x)/(L-2d)\le x=L-3d$; for $P=2$ it equals $3d-L$. Both are below $k/4$. Thus $d/k\sim u$ is unbounded.

**Region B.** Alternatively $k\ge1024$, $0<d\le2k$, $2L\le kd$, $L\le k^2-60k$ suffice. Here $P\ge3$: if $L=6k-2$ or $6k-1$, using $ab\le\lfloor(L+2)^2/4\rfloor$ and $c\ge\lceil(L+2)/2\rceil+1$ gives $d<k$ or $d<2k$, respectively. For $3\le P<8$, $x(d-x)/(L-2d)\le3d/16$ by maximizing $z(1-z)/(1+z)$ on $[0,1]$. Thus $I\ge k/4$, $L<16k$, and $d+I(I-1)-28d\ge L-2k$ for sufficiently large $k$; at the stated cutoff use $2\lfloor(2d-2)(k-1)/m\rfloor<25d$ since $k\ge1024$, giving $I(I-1)\ge k^2/16-k/4>62k>L-2k+24d$. For $8\le P\le k/4$, $I\ge k-d/(2(P-2))\ge5k/6$ and $L\le k^2/2+2k$, sufficient for (2). For $P>k/4$, $M\le\lceil2k/(k-8)\rceil\le3$, so $I(I-1)\ge k^2-9k$, again sufficient.

## 6. Scope and audit

[PR 186426](https://github.com/lefttosolve2/open-math-agents/pull/186426) and the proved five-slice neighbor child remove $(4,b,b+1),(5,b,b+1),(4,2t,2t+2),(6,2t,2t+4)$ from the [live residual](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.H2). The H3 work at [8c90f442](https://github.com/miracleyacchi-lab/open-math-research/tree/8c90f442e01f04626716a235d2b2e1dad5826a9b/Friedland/Workstreams/RECT-H3) also includes marked-block and sharp biaxial-growth criteria. They remain separate sufficient routes. The delta since the prior c28688c4 inventory consisted, under Friedland, of the ledger update and 12 integrated files; the [prior audit](https://github.com/miracleyacchi-lab/open-math-research/blob/8c90f442e01f04626716a235d2b2e1dad5826a9b/Friedland/Workstreams/SHARED-GEOMETRY/2026-12-14/astra-ultra-integrated/AUDIT_AND_SMALL_GRID.md) describes the earlier coverage. None of these checks is an exhaustive independent review of every proof.

The pole and collision argument addresses the exact ceiling in [Friedland §5](https://arxiv.org/pdf/0805.3777#page=12), rather than assuming the desired result from a general induction principle such as [Abo–Ottaviani–Peterson](https://arxiv.org/abs/math/0607191). A universal theorem would still have to handle all admissible formats that escape these criteria, e.g. where no permutation meets the conormal and transport budgets. Failure of a criterion says nothing negative about the conjecture.

