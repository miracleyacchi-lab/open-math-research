# A directed-mark theorem closing the entire e = 1 head range for odd square axes

2026-12-14. Target [SQUARE-H2](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.H2), [official Lean parent](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.lean) blob 9db47a73a371230a4a82175a6afa8d45ca6c8ddc. Mathematical argument, not new Lean evidence. Here e is the head defect 2h+2−a, not a tensor coordinate.

## Statement

Let $a=2h+1$ with $h\ge7$, $a/4<k\le a$, $m=h+2q$, $r=aq+k$. Write
\[
 u=a-k,\quad d=4k-a,\quad y=h^2-k,\quad x=y-2(h-1),\qquad N=kx+uy.
\]
Then **$qd\ge N$ suffices** for $r$ genuine tangent triples spanning $\mathbb C^a\otimes\mathbb C^m\otimes\mathbb C^m$. This is exactly the necessary dimension inequality. In particular, for every odd $a\ge15$, all
\[
 m\ge a,\quad m\equiv (a-1)/2\pmod2,\qquad 6m\ge(a-2)(a-5)
\]
satisfy the official bounded-grid conclusion at critical rank. Indeed
\[
 r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil
 =aq+\left\lceil\frac a4+\frac{a(a-2)^2}{4(a+2m-2)}\right\rceil,
 \qquad r(a+2m-2)-am^2=qd-N.
\]
The displayed lower bound is exactly $k\le a$. The previous e=1 paired-receiver threshold had leading coefficient $1/2$; here it is $1/6$ for this parity. This is an alternative symbolic route within an existing paper-proof project, not a claim that all those formats were previously unknown.

The only older local ingredients we need are the small-$k$ theorem and one-mark triple from [e1-symbolic-receivers](../../../SQUARE-H2/2026-12-14/e1-symbolic-receivers/PROOF.md) and [e1-paired-receivers](../../../SQUARE-H2/2026-12-14/e1-paired-receivers/PROOF.md). In particular we do not assume arbitrary split-graph gluing or the success of any finite rank search. The directed construction uses the same first-basis degeneration idea as [e3-cyclic-receivers](../../../SQUARE-H2/2026-12-14/e3-cyclic-receivers/PROOF.md), but now permits many-to-one arrows and variable capacities. 

## Conormals, and a two-line way to normalize a directed mark

Split each long axis into a common $h$-core and $q$ distinct two-planes. Use $k$ marks $(e_j,Y_j,Z_j)$ on the cores and $a$ pure points $(X_i,y_i,z_i)$ on each head, its two-planes plus the cores. For $k\le h$ use coordinate core marks. Otherwise take generic marks so any at most four $Y$'s, respectively $Z$'s, are independent. The core conormal splits by first coordinate into bilinear spaces $K_i$ of dimension $x$ on marked indices and $y$ otherwise. All slices vanish on every mark pair, and a marked slice vanishes on both of its own mark lines. The dimensions follow from independent cell evaluations: for an unmarked slice put the pairs on distinct cells, and for a marked slice place its own pair first and all other pairs in distinct cells of the complementary square. Here $k-1\le(h-1)^2$. Intersect the corresponding nonempty polynomial opens with the independence conditions.

On a head let $T_i$ be the bilinear slice in first direction $X_i$. Own long arms require $T_i(y_i,-)=T_i(-,z_i)=0$, and all other first arms give $T_i(y_l,z_l)=0$ for $l\ne i$. Variables outside the core with both long indices in this head plus cores are called private. For a directed mark $j\to i$, $i\ne j$, impose
\[
 e_j=X_j+\epsilon X_i.
\]
Then the two private equations of its mark in the first long axis are equivalent, for $\epsilon\ne0$, to
\[
 T_i(y_j,Z_j)=0,\qquad (T_j+\epsilon T_i)(v_j,Z_j)=0,
\]
where the private projection of $v_j$ complements that of $y_j$. In fact we can use the full $y_j$ by the core mark equations; the own arm kills $T_j(y_j,Z_j)$ exactly. The other long axis gives $T_i(Y_j,z_j)=0$ and the corresponding complementary equation. **This retains all direct core terms**, even when several arrows land at the same point. The equations after normalization are regular at zero. In an all-directed head leave the unmarked rows $e_l=X_l$; the first basis exists near zero since the defining matrix is the identity at zero. At zero the resulting equations separate by label, for arbitrary directed cycles and collisions.

### Directed receiver lemma

If label $i$ has $n$ incoming arrows and marked indicator $b\in\{0,1\}$, put $s=n+b$. For $1\le s$, $s\le4$, $h-s\ge n-1$, its limiting system detects **any prescribed** subspace of $K_i$ of dimension at most $2s-1$, together with all its private variables. Here and below detection means injectivity after restricting the indicated core variables; it gives that many independent residual rows after private elimination.

For one label specialize its own long pair to the first private vectors $e_0,e_0$ with zero core. Own arms leave
\[
 Lvw+vR(Z)+wC(Y)+F(Y,Z)
\]
with $v,w$ the second private coordinates and $F$ the core slice. When $F=0$, the $s$ incident marks force $R,C$ to vanish on their $s$ corresponding lines, taking incoming private factors $e_1,e_1$. For $n>0$ choose the incoming long pairs $(e_1+U_j,e_1)$, the first $U_j=0$ and the others independent modulo the $s$ first core lines. Their evaluations pivot $L$ and $n-1$ entries of $C$. For $n=0$ use an ordinary evaluation for $L$. Use further pure pairs to pivot remaining covectors by setting just one private coordinate to one and the opposite core vector to a basis direction. In total $1+2(h-s)$ of $a-1=2h$ evaluations are used, including all incoming positions. The other $2s-1$ are free pure core evaluations. Rank-one evaluations span the dual of any prescribed test subspace, so make these kill $F$ on it **first**, then apply the private argument. This proof is of a nonempty minor-open, so zero projections used for the witness pose no problem: intersect with nonzero private projections and the finite complementary-vector charts, using determinants cleared of denominators. Equivalently take each $v_j$ a fixed private vector with independent projection on the selected open; changing it adds a multiple of an already imposed equation and rescales.

In particular each marked label receives $1+2n$ units, each unmarked $2n-1$. The sum is $d$. A directed mixed pair gives one unit on each endpoint.

### Concentration, including a parity-correction triple

A pair with $j=1$ or $2$ marked endpoints can put all $2(2j-1)$ units on either endpoint. In addition, **one extra marked singleton can point into a mixed pair**, giving one unit on the singleton and **four** on either one of the two endpoints. These assertions concern arbitrary prescribed subspaces of the stated dimensions, not just independent single directions.

Indeed use $X_\pm=e_I\pm e_J$ and own pure long pairs $e_0,e_0$ and $e_1,e_1$, with zero cores. With only one target active the two core matrices are copies of $F$ up to signs. The two other-member first evaluations kill the two scalars $L$. The marks within the pair impose $j$ independent line conditions on each of $R,C$ in each slice, by independence of the two complementary private coordinates. The other $a-2$ evaluations have shared core pairs but independently adjustable private coefficients for the two slices. Each slice has $2(h-j)$ private pivots left, hence $2j-1$ surplus positions. Choose disjoint surplus sets for the two slices; at its own surplus positions make the private coefficients zero. On each complement use the two coordinate coefficient choices to pivot the two covectors. All pivot conditions on shared core pairs are nonempty polynomial opens, as is independent evaluation of the target space on the union of the surplus sets. Their intersection gives the claim.

For the extra singleton $l$ use $e_l=X_l+\epsilon X_+$, keeping the pair basis as above. Normalize its mark as before; at zero the singleton system has $s=1$ and the pair gets two extra equations on the plus slice. To witness pair rank use
\[
 y_l=e_0+e_1+U,\qquad z_l=e_0+e_1
\]
with $U$ independent of the two incident first core lines. With $F=0$ the extra mark kills an additional line on each plus covector, and the evaluation at $l$ pivots $C(U)$ in **both** slices. The plus slice has $2(h-2)-1$ pivots left and the minus slice $2(h-1)-1$; among $a-3$ other positions the surpluses are therefore three and one. Choose disjoint sets as above. The extra line equations can contain $F$; this does not matter because only ordinary first-arm evaluations kill $F$ before the private-pivot argument. The singleton's own minor is obtained separately by the directed proof; intersect the opens on the same long-factor space. In these pair arguments $a-2\ge6$ and $a-3\ge4$.

### Assembly rule

In every head, partition into disjoint groups with the indicated first bases. For a one-target pair or triple ignore the other core slices of that group for the local test, but keep **all** private variables. In a directed system every label has separate limiting equations. In the extra-singleton construction the singleton separates from the pair in the limit. The older one-mark/three-label receiver used below similarly detects one prescribed direction of one selected slice, with the other two core slices ignored. For any fixed head, separate witnesses give nonempty rank-opens on the *same* affine space of all pure long factors; each group's first-basis parameters can be chosen independently, because other first arms supply evaluations without using their first factors. Thus all group witnesses work simultaneously. The minor arguments also apply with no target to prove private injectivity.

If total capacities over the heads meet dimensions slice by slice, trim excess and process the heads in order. For each selected slice take a test subspace of the assigned dimension inside the common kernel of its earlier limiting residual rows. Detection extends the independent rows on that slice. Thus the final projected residual minor is invertible at $\epsilon=0$. To justify projection in a one-target group, first hold unwanted slices zero and pass back to a common nonzero $\epsilon$ retaining the projected rank and private pivots. Then scale the unwanted first coordinates of this head by $t$ and others by one. For $t\ne0$ this transforms actual pure first factors, preserves the mark lines projectively and the private variables by an invertible change, and multiplies the core residual columns by precisely these scalars. Consequently the projected minor is the limit at $t=0$ and persists for some $t\ne0$. Equivalently all steps use Schur complements on full-private-rank charts. No singular configuration is claimed as a witness.

Finally an ordered cross rectangle between distinct private planes is killed by the two actual long arms: in the first head take first factors $e_i$ and private nodes $(1,s_i)$, and in the second take $e_j+e_{j+1\bmod a}$ and $(1,t_j)$, with each node list distinct. The first constraints leave slices $(-s_i,1)\otimes w_i$, the second force both adjacent $w$'s to vanish at each node by independence, hence every $w_i=0$. Intersect these nonempty opens with the local/core open on the unrestricted supported-factor space. The nonzero full Jacobian minor has total degree at most $2am^2$, so repeated univariate interpolation gives factors in $\{0,\ldots,2am^2\}$ **before** the arbitrary target tensor, exactly as in the official definition.

## Arithmetic without an allocation gap

### $k\le h$

For $k\le\lfloor a/3\rfloor$ apply the earlier e=1 symbolic theorem. For $\lceil a/3\rceil\le k\le h$ and $qk\ge uy$ apply the earlier e=1 paired theorem. We close the omitted case $qk<uy$.

Put $c=a-2k=u-k$, $b=k-c$. Since $N-dy=2cy-2k(h-1)\ge0$, $q\ge y$. Also
\[
 0>kN-duy=c^2y-2k^2(h-1).
\]
Thus $c/k<\sqrt{2/h}$ since $y\ge h(h-1)$. Hence $c\le k/2$ for $h\ge8$; for $h=7$, $2k+c=15$ and the same strict bound force $c\le k/2$ as well. In particular $b\ge c$.

In each head use $c$ triples (one marked and two unmarked labels, one unit on one unmarked label) and $b$ mixed pairs. Normally a pair gives one unit each. A doubled pair sends both units to its unmarked endpoint. There must be $c$ holes among unmarked labels per head, and we want $D=uy-qk>0$ doubles overall. This supplies exactly $uy$ unmarked units and leaves $bq-D=qd-uy\ge kx$ marked units.

For each unmarked label choose a double count $D_i$ balancing $D$ by floors and ceilings. Give it $H_i=q-y+D_i$ holes and $q-D_i-H_i$ ordinary slots. These are nonnegative: $D/u\le cy/u\le y/3$, so $2D_i\le y$. The hole total is $qc$. Make a bipartite multigraph with the $u$ labels on one side. On the other side put $c$ buckets of $q$ holes, and $k$ buckets of $q$ non-holes, packing all doubles first so at most $\lceil D/q\rceil\le c\le b$ non-hole buckets contain doubles. Fill the slots by their label counts. Both sides are $q$-regular, so repeating Hall's perfect matching gives $q$ colors, the heads. Each head has $c$ holes and at most $b$ doubles, hence at least $c$ ordinary labels. Pair the holes with $c$ ordinary labels in the triples, allocating the others to pairs. Assign marked winners cyclically to the ordinary pairs; each gets at least $\lfloor(bq-D)/k\rfloor\ge x$ and each head has distinct winners. Fill remaining marked slots arbitrarily. This proves the lower range.

### $k>h$: directed allocation

Set $w=2k-a=k-u>0$, $d=a+2w$. Use $Q=\lceil N/d\rceil\le q$ heads for covering the core; extra heads need only private rank and can repeat a directed pattern below. A basic head sends one arrow to every unmarked label and distributes $w$ additional arrows. Up to two extras may land on any label: marked indegrees at most two, unmarked at most three, so the receiver lemma applies. Given these counts match the $k$ sources to the $k$ destination slots forbidding self-loops. A single source has an allowed slot since no marked destination occupies all slots; two or more sources together see every slot. Hall applies. Every label receives one unit plus twice its number of extras.

Over $z$ basic heads any prescribed nonnegative integer totals of extras with sum $\le zw$ and each $\le2z$ can be met. Extend the totals to $zw$ without exceeding $2z$, and write each label in a contiguous run of its total length, assigning the resulting list cyclically to the $z$ heads. Each head gets $w$, each label at most two per head.

If $k=a$, send one arrow per destination in a cycle. Then $3Q\ge x$ and there are no unmarked labels.

If $w=1$ then $k=h+1$, $u=h$, $x=h^2-3h+1$, and $N-dx=4h-2$ gives $Q=x+2$. Use two special heads: each has $h$ mixed pairs, all pointing their full capacity to unmarked endpoints, and one remaining marked singleton pointing into one of the pairs as in the extra-singleton construction. Thus each unmarked endpoint gets at least two per special head. In the other $z=x$ basic heads every marked label gets at least $x$ altogether. The unmarked labels need at most $(y-x-4)/2=h-3$ extras apiece, totaling $h(h-3)\le x$. This suffices.

Suppose $w\ge3$, $k<a$. We have
\[
 x-Q\ge4,\qquad y\le5(Q-1).
\]
For the first inequality it suffices that $w(x-4)\ge u(h-1)+2a$, since $dx-N=2wx-2u(h-1)$. Subtracting the right side, this is an increasing function of $w$ on $[3,a]$ (substitute $k=(a+w)/2$; its derivative at $a$ is $h^2-\tfrac92 h-4>0$). At $3$ the difference is $2h^2-11h-15>0$. For the second use $Q\ge x/3$, $x\ge h^2-4h+2$ and $2x\ge6h+9$ for $h\ge8$. If $h=7$, $x\ge23$, $d\le41$ give $Q\ge\lceil345/41\rceil=9$ and $y\le40$.

If $x-Q$ is even, take $z=Q$. For dimension $n_i=x$ or $y$, require $(n_i-z)/2$ extras. These are integers between zero and $2z$, with sum at most $zw$ by $N\le Qd$.

If $x-Q$ is odd, then $x-Q\ge5$ and $Qd-N$ is odd and positive. Take $z=Q-1$ basic heads. In one corrective head use $u$ mixed pairs, a marked singleton pointing into one of these pairs, and $(w-1)/2$ double-marked pairs. Each pair concentrates on one endpoint. Its capacities are two for ordinary mixed pairs, four for the augmented mixed pair, six for double-marked pairs, and one separately on the singleton. Write $c_i$ for these capacities by label including zeros. They sum to $d$ and only one is odd. The required extra counts
\[
 \left\lceil\frac{n_i-z-c_i}{2}\right\rceil
\]
lie in $[0,2z]$ because $x-z\ge6$ and $y\le5z$. Their sum is $(N-az-d+1)/2\le zw$, using the positive odd slack. This proves the claim for every $k$.

## Scope and formalization audit

This proof leaves the opposite width parity and smaller widths outside **this** criterion. For example the existing e=3 cyclic argument supplies its own bound; no improvement to that bound is inferred here. This result is neither a Lean term nor an upstream acceptance. It replaces an allocation obstruction in one symbolic route and is not a proof of arbitrary split graphs.

For orientation, the earlier [packed jet closure](../../../SQUARE-H2/2026-12-13/packed-jet-closure/PROOF.md) records strict checks for both large parities (including all $a\ge24$), superseding the older even-only summary. The subsequent [Fixed74.exact_iff](../../../SQUARE-H2/2026-12-13/binary-pivot-74/Fixed74.lean) reduces the official square statement to 74 specific bounded-square hypotheses in that persisted route; it is not itself an unconditional H2 proof. No old kernel jobs were restarted. The companion script checks the integer allocations, not tensor rank, formal proofs or official acceptance.

