# A simultaneous boundary construction: $c=L$, including odd-by-odd

Throughout $4\le a\le b<c$ and $L=a+b-2$. The rank at $c=L$ is $\lceil ab/2\rceil$. If $a$ is even, slice along $b$ with $K=a/2$; if $b$ is even, slice along $a$ with $K=b/2$. In either case [sliced matching, case 2](../sliced-matching-transfer/PROOF.md) applies: its budget is an equality, the remaining dimensions are at least $2K$, and the sliced axis has at least two coordinates. We prove the remaining odd case over $\mathbb C$. It is useful for the noncontained Gale question since the prior projection lemma forces $p=c,\ s=1,\ c\ge L$ down to this boundary.

Write $a=2u+1,\ b=2v+1$, $2\le u\le v$, $c=2u+2v$, and put
$$
 g=v-1,\qquad n=3u+1,\qquad t=(ab-1)/2=ga+n.
$$
Except at $(a,b)=(5,5),(7,7)$, we prove that $t$ ordinary affine Segre tangents and one extra $x_*\otimes y_*\otimes C$ span $A\otimes B\otimes C$. Their dimensions add exactly to $abc$ since $t(2c)+c=abc$. Adding the rest of the last tangent is unnecessary.

Split $B$ as $g$ two-dimensional groups $V_j$ and one three-dimensional group $V_0$. Mark $a$ points with second factor in each $V_j$, $j>0$, and $n$ points with second factor in $V_0$. The first and third factors are unrestricted. Before the extra summand, the tangent sum is a direct sum over groups of the following local sums: all ordinary local tangents of its own labels and $x_i\otimes V_j\otimes z_i$ for all exterior labels. This follows by splitting the entire second-factor variations; the other two variations are internal. Write $S_j$ for the annihilator of that local sum. The last summand tests the map
$$
 \bigoplus_j S_j\longrightarrow C^*,\qquad
 (T_j)\longmapsto\sum_j T_j(x_*,y_{*,j},-),
 \quad y_*=\sum_j y_{*,j}.
$$
The component $y_{*,j}$ is freely selectable and each group's internal second vectors occur in no other local system. A local construction need only exhibit a nonempty open rank condition: the shared first and third marks, together with $x_*$, range over one irreducible parameter space, so finitely many such open conditions hold simultaneously.

## Two-dimensional groups: movable residual line

Fix one $V=V_j$, $j>0$. Its internal $x_i$ form a basis of $A$ and its internal $z_i$ span an $a$-plane $Z\subset C$. Let $D=C/Z$ have dimension $d=b-2$, odd. Choose nonzero forms $U_i$ on $V$ killing the internal $y_i$, pairwise nonproportional. Internal tangency is equivalent to
$$
 T(x_i,-,z)=U_i f_i(\bar z),\quad f_i\in D^*.
$$
Indeed the $z$ variations give the factorization by $U_i$, the own $y$ variations kill $f_i(z_i)$, and the $x$ variations kill $f_i(z_j)$ for $j\ne i$ since $U_i(y_j)\ne0$. Each of the $t-a=(ad-1)/2$ exterior pairs $x=\sum_i h_i x_i,z$ imposes
$$
 \sum_i h_i U_i f_i(\bar z)=0 \quad\text{in }V^*.
$$
Generically $\dim S_j=1$. More strongly, for fixed general first and third data and $x_*$, as the internal second vectors and $y_{*,j}$ vary, the evaluations of the residual lines span **all** $Z^\perp$.

Here is an explicit open-condition proof. Number the first five basis labels $0,\ldots,4$, and set
$$
 U_0=(1,\lambda),\quad U_1=(1,0),\quad U_2=(0,1),\quad
 U_3=(1,1),\quad U_4=(1,-1)
$$
with any remaining $U_i$ on distinct lines. Use $d$ distinct $\lambda$ avoiding coincidences. Take $x_*=x_0$ and $U_0(y_{*,j})=1$ at all these values. Let $e_1,\ldots,e_d$ be a basis of $D$. Pair up all labels after label $4$ and for each pair and each $\bar z=e_l$ take the exterior first vector to be the sum of that pair of basis vectors. This eliminates all their $f_i$ independently.

For each odd $l$ use two exterior tests at $\bar z=e_l$, with first vectors
$$
 x_0+\epsilon_l(x_1+x_2),\qquad x_3+x_4,\qquad
 \epsilon_l=(-1)^{(l-1)/2}.
$$
For each even $l$ use the two first vectors
$$
 x_1+x_2,\qquad x_0-x_3+\tfrac13 x_4 .
$$
At each column these determine the four other coefficients in terms of $b_l=f_0(e_l)$. For each odd $l<d$ add one exterior test at $\bar z=e_l+e_{l+1}+e_{l+2}$ with first vector
$$
 x_0+\epsilon_l(-x_1+x_2)+x_3+x_4 .
$$
Substituting the preceding equations, the three columns contribute respectively $2(1,0)b_l$, $2(\lambda,1)b_{l+1}$ and $2(0,\lambda)b_{l+2}$. Thus $b_i+\lambda b_{i+1}=0$ for $1\le i<d$. This uses precisely $(a-5)d/2+2d+(d-1)/2=(ad-1)/2$ exterior pairs. The residual line is unique, and its evaluation at the extra pair is proportional to $((-\lambda)^{d-l})_{l=1}^d$. Vandermonde gives the asserted span. This simultaneous assertion for finitely many values is open by the rank tests and local kernel coordinates. The example is allowed to specialize exterior first and third vectors independently of other groups since it establishes a nonzero polynomial condition for this group only.

## Three-dimensional group

For $V=V_0$ we establish two generic conclusions:
$$
 \dim S_0=c-g=2u+v+1,\qquad
 S_0\to C^*,\ T\mapsto T(x_*,y_{*,0},-)\ \text{is injective}. \tag{1}
$$
They are two open maximal-rank assertions, so the exterior choices for their proofs may differ. Use the first $n$ coordinate columns of $C$ as the internal $z_i$; there are $d_0=c-n=2v-u-1$ free columns. The first and second internal marks $(x_i,y_i)$ in $A\times V$ are general. An annihilator is a column list of bilinear forms, written as maps $F:A\to V^*$. Every column belongs to the common $W$ annihilating all $n$ internal pairs, of dimension $3u+2$. At column $i\le n$ it also kills the two own directions, so belongs to $H_i$ of dimension $u$. For the injectivity test alone, add the common pair $(x_*,y_{*,0})$ to the scalar equations in every column. Then $\dim W=3u+1$ and $\dim H_i=u-1$. Use $\varepsilon=0,1$ for these two problems. The dimensions follow from independent general rank-one evaluations, in the own quotient of dimensions $(a-1)\times 2$ for $H_i$.

A test with first vector $x$ and third vector $\sum h_l e_l$ evaluates $\sum h_l F_l(x)\in V^*$. At $l_0=\lfloor(u-\varepsilon)/2\rfloor$ common general first vectors, each $H_i$ maps onto $l_0$ copies of the plane $y_i^\perp$: its kernel has dimension $u-\varepsilon-2l_0$ by passing to the further first quotient and imposing the $n-1+\varepsilon$ other scalar pairs. For each of these vectors, group $3u$ of the marked columns into $u$ triples. Two tests on each triple, with column combinations $(1,0,1)$ and $(0,1,1)$, are independent and eliminate the corresponding three plane values: a common value lies in the intersection of three planes, which is zero. For $\varepsilon=1$ also use one test on the last column to kill its plane value. For $\varepsilon=0$ do not use that test. In analyzing later independence for $\varepsilon=0$ we may restrict to the smaller subspace where even that last plane value is zero.

Every free column can be tested at $u$ first vectors spanning a subspace $Y$, leaving dimension $2-\varepsilon$. This follows in the quotient of first dimension $u+1$. We record the flexibility of evaluation at one further general first vector $x$. For $\varepsilon=0$, the two-dimensional residual can be made to evaluate isomorphically onto any chosen $y_i^\perp$. Take $Y$ containing $x_i-x$ and $u-1$ other general vectors. Then modulo $Y+\langle x\rangle$ the other $3u$ projected pairs are a basis of a $u\times3$ space. This verifies independence of the original equations, injectivity at $x$, and the stated plane image. For $\varepsilon=1$ instead put $x_i-x,x_j-x$ into $Y$ with $u-2$ further general vectors. The other $3u$ projected pairs give the same basis argument, and the residual line evaluates onto $y_i^\perp\cap y_j^\perp$. In both cases the needed assertions are simultaneous open conditions for the finitely many choices of $i,j$: for any fixed prescribed subset the quotient is independent of the other pairs. The possible lines span $V^*$, using the three pairwise intersections for the first three independent $y$ vectors.

### Independence before the extra summand

Now $\varepsilon=0$. There are $N=ga=(v-1)(2u+1)$ exterior tests available. First use the $2u\lfloor u/2\rfloor+ud_0$ tests specified above, or a subset if already sufficient. When $u$ is even the remaining demand if positive is $v-u-1\le\lfloor d_0/2\rfloor$. Pair free columns and use a mixed test on each pair, choosing distinct residual planes at a common first vector; this gives three independent scalar equations. When $u$ is odd the remaining demand is $v-1$. There are $n$ marked residual lines in the smaller subspace described above. At one further common general first vector each has nonzero evaluation, since each is a nonzero linear map. Pair $\min(n,d_0)$ of them with distinct free columns whose residual planes avoid their respective nonzero vectors. Each pair gives a full test, and extra free columns can be paired among themselves as before. The number of available tests is at least $v-1$ since $d_0\ge v-1$ and $\lfloor(d_0+n)/2\rfloor=u+v$. Use any required subset. These choices show independent rank $3N$ for the exterior equations. The initial dimensions give $\dim S_0=nu+d_0(3u+2)-3N=2u+v+1$.

### Injection after the extra summand

Here $\varepsilon=1$. The preceding plane tests and the free-column tests use $(2u+1)\lfloor(u-1)/2\rfloor+ud_0$ exterior labels. If $u$ is odd the remaining $v-1-(u-1)/2$ suffice to kill the $d_0$ free residual lines in batches of at most three. Each batch uses a common first vector and one combined column test: choose independent evaluation lines using the freedom above.

When $u$ is even, one residual line also remains at every marked column. We verify that at a general common further first vector the images of **any three** marked residual lines are independent. Quotient the first space by the $(u-2)/2$ common first vectors. Its dimension is $D=3u/2+2$. There are $2D-2=3u+2$ general scalar pairs including the extra one. At marked index $i$ the residual line consists of maps $F_i$ killing $x_i$, with image in $y_i^\perp$, and killing all scalar pairs.

Fix three indices $1,2,3$. To analyze the first two maps use coordinates $y_1=e_1,\ y_2=e_2$, normalizing all other marks to third component $1$. Write $F_1=(0,A,B), F_2=(C,0,D')$ with entries linear forms on the quotient. For $F_1$, $A$ annihilates $x_1,x_2$, $B$ annihilates $x_1$. Given the general first marks, $[A:B]$ is general in the resulting projective space: on the open where all $A(x_l)\ne0$ for $l\ge3$, the $2D-4$ ratios $-B(x_l)/A(x_l)$ determine the second coordinates of those marks. Conversely the corresponding linear conditions for generic second coordinates have unique projective solution by the preceding quotient count, and generic solutions have these nonzero denominators. For the latter point, at a fixed $l\ge3$, if $A(x_l)=0$ then $B(x_l)=0$. In the additional first quotient by $x_l$ the remaining $2D-4$ pairs other than $1,l$ give a basis of the $(D-2)\times2$ space, impossible for a nonzero form. Thus the rational maps are inverse on dense opens. Likewise $[C:D']$ is general using the independent first coordinates of the marks $l\ge3$. In particular $A$ is not proportional to $C$, since the common annihilator of $x_1,x_2$ has dimension $D-2\ge2$, and $A(x_3)\ne0$. Each map has rank two. Change the last basis vector to $y_3$, retaining $y_1,y_2$. Now
$$
 F_1=(0,A,B'),\qquad F_2=(C,0,D''),\qquad F_3=(E',F',0).
$$
If their evaluation determinant vanished identically, then $A D'' E'+ B' C F'=0$. The linear factor $A$ is not proportional to $B'$ by rank two, nor to $C$, nor to $F'$ since $F'(x_3)=0$. This contradicts unique factorization. Generality and the finite number of triples prove the assertion.

There are $v+u/2$ remaining tests for $c=2u+2v$ lines, at least $\lceil c/3\rceil$. Group them into batches of size at most three; any marked lines in a batch have independent evaluations, and the freely chosen lines can complete an independent set. One combined test per batch kills them. Adding unused labels if necessary does not affect injectivity. This proves (1).

## Simultaneous final evaluation

Let $H\subset C^*$ be the image in (1), of codimension $g$. For $j>0$ the attainable evaluation lines span $Z_j^\perp$, with $Z_j$ the span of that group's internal third vectors. For general marks the $Z_j$ are general $a$-planes. Thus the $Z_j^\perp$ jointly span $C^*$ if $g(b-2)\ge c$. This holds except for $(a,b)=(5,5),(7,7)$: it is worst at $a=b$, and for $b=7$ also holds at $a=5$.

In $C^*/H$ the rank of the sum of any subset of these $g$ projected subspaces depends generically only on its cardinality, by permutation symmetry of the groups, the irreducible data space, and generic constancy of finitely many ranks. Dependence of $H$ on their exterior data does not matter. The rank function is submodular, so its successive increments are nonincreasing. Its total is $g$, hence at every subset of size $j$ the rank is at least $j$. By the linear independent-transversal lemma one can choose independent representatives in the quotient. For completeness that lemma follows by induction: for a proper nonempty tight subset solve there and then modulo its sum; if there is none, pick one nonzero representative and pass to its quotient, preserving the inequalities for the others. By determinant multilinearity independent representatives also exist among actual attainable evaluation vectors, not just their spans. Their choices are independent across groups because internal second vectors of one group do not enter any other's equations and neither do their separate $y_{*,j}$ components. Consequently the last evaluation is injective, proving the claim.

For the two exceptions $(5,5,8)$ and $(7,7,12)$ the original full tangent rank was verified using the published rank-five JS witness routine, prime 1009 and seed 1 in both cases. These checks use the ordinary last tangent, and only the rank conclusion rather than the stronger special configuration is needed there.
