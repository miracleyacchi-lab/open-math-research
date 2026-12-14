# Large residuals in rectangular H3 by simultaneous output interpolation

**14 December 2026. Mathematical proof, not a Lean or official-checker result.**
Target: [Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3), including its [remaining child H3.R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.lean), **not** the different R2.H3 boundary problem.

## 1. Result

Let $4\le a\le b<c<(a-1)(b-1)$ and write
\[
 L=a+b-2,\qquad n=\left\lceil\frac{abc}{L+c}\right\rceil=kc+y,
 \quad 0\le y<c,\qquad d=ab-n-kL.
\]
Here $n$ is the requested number of points; $d$ denotes the residual $\Delta$, not the grid size. For **every real $C\ge6$**, the exact H3 conclusion holds if
\[
 \boxed{L\le Ck,\qquad k\ge8192C^2,\qquad k/3<d<L.} \tag{1}
\]
There is no parity, divisibility, or positive-slack condition. In particular the theorem goes beyond the $k\ge3d$ sector, including $d>L/2$ where even one output per source need not fit.

The key change from the earlier multiple-collision proof is that **a pair of enlarged form spaces suffices for an entire batch of outputs**, rather than two groups for just one output. With joint interpolation before the repair, the defect is $O(C^2y)$ rather than $O(dy)$. A pair can also handle a whole batch after forbidding stale and bad donor pairs. The large threshold is for transparent bookkeeping; no optimization is claimed.

For context, $L\le Ck$ is **not** simply a bound on $c/b$. For each fixed $M\ge1$, however, $c\le Ma$ and sufficiently large $a$ imply the first two inequalities: $k\ge a/(M+2)-1$ and $L\le (M+1)a$, so one may take $C=2(M+1)(M+2)$. This implication still leaves the displayed condition on $d$ in this note.

### Background and dependencies

We use [the actual-factor multiple-collision construction](https://github.com/miracleyacchi-lab/open-math-research/blob/8afc90b150664799c70e7b6f104609c66135d276/Friedland/Workstreams/SHARED-GEOMETRY/2026-12-14/astra-ultra-integrated/RECT_H3_MULTI_COLLISION.md) (reproduced in §§5–6), not an assumption of generic independent normal planes. We use the sibling **bad-pair lemma**, §2 of the companion graph-incidence proof, with its precise statement in §5. A proof is included there for independence of this note. The global status of [Friedland's conjecture](https://arxiv.org/abs/0805.3777) is not inferred from this parameter region. The [sharp zero-embedded biaxial step](https://github.com/miracleyacchi-lab/open-math-research/blob/797ded45a395bcea650e659752ffce991d74648d/Friedland/Workstreams/RECT-H3/2026-12-14/sharp-biaxial-growth/PROOF.md) is a different tool; the present argument needs no induction seed.

### Arithmetic used below

Positive $d$ gives $ab=k(L+c)+y+d>k(L+c)$ and $cd\le yL$ by the ceiling. In particular $y>0$. Put $S=a+b$. Since $c\ge b+1$, we have $k<S^2/(4(3S/2-1))$. The right side is increasing for $S\ge8$ and at $S=6k-1$ is less than $k$, so $L\ge6k-2$ and $c\ge3k$. Further
\[
 (a-2k)(b-k)>k(2k-1)
\]
by expanding $ab>k(a+2b-1)$; here $b>k$ follows from $ab>k(L+c)$. As $b-k<Ck$, we may put
\[
 T=\lfloor k/(32C)\rfloor,\quad
 T\ge k/(64C)\ge16,\quad a,b\ge 2k+T,\quad
 y\ge cd/L>k/C\ge T .
\]

## 2. Form spaces and actual output conditions

Work over $\mathbb C$ with bilinear duality. Choose $n$ general pairs of first and second factors in spaces of dimensions $a,b$. Separate them into $c$ groups, each containing $k$ pairs, and $y$ individual output pairs $(p_h,v_h)$. Let $u(i)$ denote the preceding group in a single cycle of length $c$. Write $X_i,Y_i$ for the spans of the factors of group $i$, and $W$ for the bilinear forms zero on all $n$ pairs. Define
\[
 B_i=\{F\in W:F(X_i,-)=F(-,Y_i)=0\},\qquad
 K_i=\{F\in B_i:F(X_{u(i)},Y_{u(i)})=0\}.
\]
Their dimensions are $d+k(k-1)$ and $d$, respectively: quotient by the own spans, impose the donor rectangle for $K_i$, and count the remaining independent diagonal evaluations. The rule for independent general diagonals is elementary: on any fixed subspace of forms, pure evaluations span the dual, so general such evaluations have the maximum possible rank. All finite lists of required nonempty rank-open conditions may be intersected.

At output $h$ put
\[
 E_hF=(F(-,v_h),F(p_h,-))\in V_h=p_h^\perp\oplus v_h^\perp,\qquad \dim V_h=L.
\]
For a set of $t$ outputs, the compatible image for source $i$ consists of tuples $(f_h,g_h)$ in $V_h$ satisfying
\[
 f_h(X_i)=g_h(Y_i)=0,\qquad f_h(p_l)=g_l(v_h)\quad(l\ne h). \tag{2}
\]
Its dimension is $t(L-2k)-t(t-1)$. Indeed, modulo the own spans the $t$ output lines on each side are independent. Prescribing the $t$ rows and columns of the form gives exactly these compatibilities, with the shared diagonal already zero. The same count applies when arbitrary fixed donor cells are set to zero: the $k$ donor vectors and $t$ output vectors are independent on each side after quotienting by the own spans. In such a basis the two sets of matrix cells are disjoint.

If further general diagonal equations are imposed outside the own, donor and chosen output labels, the image is still all of (2) whenever the remaining form dimension is at least $t(L-2k)-t(t-1)$. In fact apply the independent-diagonal rule both on the original space and on the kernel of the output restriction. This observation applies also to frozen subsets of other labels.

### Two spaces fill a batch

Suppose $2\le t\le T$, and two distinct sources $i,j$ each attain their entire compatible image (2). Choose general nonzero scalar weights $z_{hi},z_{hj}$ so that the ratios $z_{hi}/z_{hj}$ are pairwise distinct in $h$. Then the sum of the two **weighted** images is all $\bigoplus_h V_h$.

First split each target output into contributions from the two own-annihilator spaces without imposing compatibility. This is possible since the two own $k$-spaces and one output line sum directly on each side. For every ordered pair $h\ne l$, correct the $p_l$-value of the first covector at $h$ and the $v_h$-value of the second covector at $l$ in the weighted contribution of $i$, subtracting the same corrections from $j$. Corrections are in the joint annihilators of the two own spans. They can be chosen independently for all ordered pairs because $2k+t\le a,b$ and all vectors in question are general. If the two corrections are $\alpha,\beta$, the two compatibility equations change by
\[
 \alpha/z_{hi}-\beta/z_{li},\qquad
 -\alpha/z_{hj}+\beta/z_{lj}.
\]
Their determinant is nonzero by the ratios. Thus (2) can be achieved without changing the target sum. The argument does not require the two donors to be disjoint from the two sources: each image is calculated on its own form space.

## 3. Exact interpolation of a small batch on the actual $K_i$

For any given $2\le t\le T$ outputs and any $1\le m\le\lfloor k/8\rfloor$ sources, the map
\[
 (F_i)\in\bigoplus_i K_i\longmapsto
       \left(\sum_i z_{hi}E_hF_i\right)_{h=1}^t
 \quad\text{has rank }\min(md,tL) \tag{3}
\]
for general factors and weights. No independence of the spaces $K_i$ is postulated.

We supply the incidence details. Put $r_0=\lfloor k/2\rfloor+1$. Every nonzero form vanishing on at least $n-k$ specified general pairs has matrix rank $\ge r_0$: the projective variety of rank at most $r_0-1$ has dimension $(r_0-1)(a+b-r_0+1)-1<kb\le n-k$, and each generic pair imposes codimension one on the incidence of a nonzero form. The dimension formula follows by choosing the image and a map onto it. If an $l$-dimensional span of independent forms has minimum nonzero rank $\ge l$, their common zero condition on one fresh pair costs at least $l$. Indeed, the incidence of a left vector and a projective dependence of its $l$ rows has dimension at most $a-l+l-1=a-1$. A deficiency $j>0$ has projective fiber dimension $j-1$, hence costs at least $j$ in the left vector, and the right vector costs $l-j$. The full-rank stratum costs $l$ directly.

Freeze the $m$ sources, their donors (a union of $f\le2mk$ pairs), and the chosen outputs. There remain $N=n-f-t$ independent general diagonal pairs. Let $H_i$ be the version of $K_i$ before those $N$ cuts. Then $\dim H_i=N+d$. The count in §2 gives the full compatible image (2), because
\[
 N\ge k(L+2)/2-k^2/4-T\ge kL/3,\qquad tL\le k^2/32 .
\]
For distinct sources, keeping only both own conditions and the other frozen diagonals gives
\[
 \dim(H_i\cap H_j)\le
 \max(0,(a-2k)(b-2k)-(f-2k)-t)
 =\max(0,N+d-kL+4k^2-2k).
\]
Thus $\dim(H_i+H_j)\ge N+md$, since $md\le kL/8$, $N\ge kL/3$ and $kL-4k^2+2k\ge kL/4$.

No minimally linearly dependent nonzero tuple of forms on a support of $l\ge2$ distinct sources survives the $N$ general cuts. Absorb the nonzero relation coefficients into the forms to make their sum zero. Before the cuts such tuples up to simultaneous scaling have dimension at most $l(N+d)-(N+md)-1$. Their span has dimension $l-1$ and for any tuple that survives generic cuts its minimum rank is at least $r_0$. Restrict the incidence to this high-minimum-rank locus. Each free cut costs $l-1$ by the preceding argument, giving negative relative dimension. The discarded low-rank locus cannot contribute for generic cuts by the rank bound. Hence any surviving tuple of nonzero entries on its support is independent.

Now impose the weighted output equations on a support of $l\ge2$ sources before the $N$ cuts. This costs exactly $tL$ by the two-space argument. Each surviving tuple is independent of span dimension $l\le r_0$, so in the same high-minimum-rank incidence each free cut costs $l$. The projective fiber dimension is therefore at most $ld-tL-1$ for generic choices. A singleton is impossible: its image dimension before the cuts is $t(L-2k)-t(t-1)\ge L>d$, using $t\ge2$, $t\le T$ and $L\ge6k-2$. Taking all supports gives (3), since the opposite bound is dimension. The finite generic-open conditions can be met for every chosen source and output subset at once.

## 4. Bounding the defect without a divisibility restriction

Use all $y$ outputs on all $c$ sources with general weights. Let $P_0,C_0$ be the kernel and cokernel of the resulting map $T_0$ from $\bigoplus_i K_i$. Set $h_0=\dim P_0$. Then $\dim C_0\ge h_0$ by $cd\le yL$. Every nonzero element of $P_0$ has support at least four by (3) applied to any three outputs and at most three sources.

Partition $y$ into $g=\lceil y/T\rceil$ batches of sizes $2\le t\le T$, possible since $y\ge T\ge16$. In each batch one can inject at most $\lfloor tL/d\rfloor$ assigned sources by (3), because $tL/d<3Ct\le3k/32$. Assign disjoint source sets to the batches, up to those capacities or until all sources are used. Temporarily zero all other weights. This witnesses a rank lower bound for the general map, hence
\[
 h_0\le gd\le 2yd/T\le128 C^2 y. \tag{4}
\]
Indeed the sum of capacities is at least $yL/d-g\ge c-g$. No claim that the final weights are block supported is needed.

## 5. Enough usable pairs in each donor

For the donor $u=u(i)$, and two distinct groups $j,j'$ outside $\{u,i\}$, take arbitrary nonzero $F\in K_j$, $G'\in K_{j'}$. For donor vertices $l,m$ define
\[
 \theta_{lm}(F)=\big(F(x_l,y_m),F(x_m,y_l)\big).
\]
An unordered pair is bad if $\theta_{lm}(F)$ and $\theta_{lm}(G')$ are dependent. Here $y_l$ denotes a second-factor vector, not the output count.

**Bad-pair lemma (companion graph argument).** Write $m_0=\lfloor(r_0-3)/3\rfloor$. There are at most
\[
 J=\left\lfloor(2d-2)(k-1)/m_0\right\rfloor\le16Ck
 \tag{5}
\]
bad pairs, uniformly in the two forms. The inequality uses $m_0\ge k/8$ under (1).

For clarity, remove the $k$ donor diagonals temporarily. Neither chosen group has this donor or is this donor. Each enlarged form space has dimension $d+k$. Their intersection is zero by the upper bound
$(a-2k)(b-2k)-n+3k=d-kL+4k^2-k<0$
on the untruncated dimension after both own conditions and the other diagonals. Every nonzero pencil combination has rank at least $r_0$ by the $n-k$ bound. Fix the two projective forms at a total parameter cost $2(d+k)-2$.

Expose the $k$ donor pairs in order. Call a new vertex exceptional if its two row covectors or its two column vectors fail independence modulo the corresponding vectors of some set of at most $m_0$ earlier ordinary vertices. For fixed previous data the pencil rank bound gives a cost at least $r_0-2m_0-1\ge2+m_0$ in the offending vector: take the union over the one-dimensional projective pencil of preimages of a space of dimension at most $2m_0$. The finitely many subsets do not change dimension. Every set of at most $m_0+1$ ordinary vertices has the indicated independence on both sides by induction.

An ordinary child with $l$ earlier ordinary bad neighbors costs at least $2+\min(m_0,l)$. Select $s=\min(m_0,l)$ of them. If both evaluations $F(x,y_j),G'(x,y_j)$ on the new left vector vanish at $h$ selected neighbors, this costs $2h$ by column independence. For every other selected neighbor the bad-pair determinant imposes a nonzero combination of its two rows on the new right vector. These $s-h$ conditions are independent of one another and of the two diagonal equations by ordinariness. Thus the total cost is at least $2+s$. This argument applies on each of the finitely many possible incidence patterns.

For generic donors we conclude $m_0 E+\sum\min(m_0,l)\le2d-2$ where $E$ counts exceptional vertices and the sum is over ordinary children. Otherwise the incidence after paying for the forms has negative relative dimension. At most $(k-1)E$ edges touch exceptional vertices, and $l\le(k-1)\min(m_0,l)/m_0$. This proves (5).

### Restricted donor spaces also cover a batch

Use at most $M_0=\lfloor k/8\rfloor$ disjoint pairs per donor. In a donor not yet exhausted let $I$ be the unused vertices, $|I|\ge3k/4$. Forbid any further at most $J$ pairs among them. In $B_i$, allow the off-diagonal donor entries only on the remaining unordered pairs, in both orientations. This space $B_i'$ has dimension at least
\[
 d+|I|(|I|-1)-2J\ge k^2/2 . \tag{6}
\]
Indeed the map from $B_i$ to its $k(k-1)$ ordered cross entries is onto, as its kernel is $K_i$ of dimension $d$. For (6) use $J\le16Ck$ and $k\ge8192C^2$. In each batch $tL\le k^2/32$, so §2 shows $B_i'$ has the entire compatible image of that batch. This holds simultaneously for all such restrictions: there are finitely many cell masks, and the unselected diagonals for each count are general outside that source, donor and chosen output set.

Consequently for **any $2g$ distinct unexhausted donors**, the corresponding $B_i'$ together map onto the entire output space for general weights. In fact assign two to each batch and zero their weights outside it; §2 gives surjectivity for this specialization. The resulting open condition holds simultaneously with the other conditions for each donor choice and mask. This is where a requirement of two distinct donors for every single output would give a much weaker estimate.

## 6. Repair on the genuine tangent system

Choose a right inverse $S_i$ from the ordered cross entries of the donor into $B_i$. For an unordered pair $e$ let $\iota_e$ insert its two coordinates in those ordered slots. For $j\notin\{u(i),i\}$ the elementary repair from $P_0$ to $C_0$ sends a tuple $(F_j)$ to the class of
\[
 \big(z_{hi}E_h S_i(\iota_e\theta_e(F_j))\big)_{h=1}^y .
\]
Starting with the zero map, greedily form a sum $A$ of such repairs with scalar coefficients. At each stage the used pairs in each donor are a matching. If $A$ is not injective, take $0\ne\xi\in\ker A$ and $0\ne\eta\in C_0^*$ annihilating its image. Before $h_0$ steps at most
\[
 h_0/M_0\le2048C^2 y/k\le y/4
\]
donors are exhausted. Thus $c-y/4\ge2g$ donors remain since $g\le2y/T$, $y<c$. For each unexhausted donor choose two nonzero components of $\xi$ outside the donor and its target; this is possible by the support bound. Exclude their bad pairs. On each remaining unused pair the two cross vectors span its two slots by (5).

If every permissible elementary repair paired to zero with $\xi,\eta$, then $\eta$ would annihilate the images of all the corresponding $B_i'$: the right inverses span every allowed pair of slots and the remaining $K_i$ part vanishes in $C_0$. This contradicts the surjectivity for $2g$ donors. Hence a permitted repair induces a nonzero map from $\ker A$ to $\operatorname{coker} A$. Adding a suitable scalar multiple increases rank, by a bordered minor about a maximal invertible minor of $A$. After at most $h_0$ steps the sum is injective from $P_0$ to $C_0$.

To realize this construction, use the third-factor basis $e_i$ indexed by groups. The output points have third vectors $(z_{hi})_i$. Within donor $u=u(i)$ put the actual third vector of label $l$ equal to
\[
 e_u+\varepsilon\left(\lambda_l e_i+\delta\sum_{j\notin\{u,i\}}w_{lj}e_j\right).
\]
A tensor annihilating the three tangent arms is a tuple $(F_i)$ of bilinear forms. The third arms require $F_i\in W$. For two distinct labels $l,m$ of one donor, evaluate the two other arms on the cross cell $(x_l,y_m)$ and subtract. After division by $\varepsilon(\lambda_l-\lambda_m)$ this gives
\[
 F_i(x_l,y_m)+\delta\sum_j
 \frac{w_{lj}-w_{mj}}{\lambda_l-\lambda_m} F_j(x_l,y_m)=0.
\]
Keep these added equations as well as the originals. At $\varepsilon=0$ the owner equations say $F_i\in B_i$; the output equations are exactly the weighted tests. In each matching give pair $(l,m)$ a common center with $\lambda_m$ the center and $\lambda_l=\lambda_m+\tau$; all centers, including those of unmatched singletons, are distinct within the donor. If the pair uses coefficient $\mu$ and source $j$, set $w_{lj}=\tau\mu$ and all its other entries zero. The limit $\tau\to0$ leaves exactly the chosen coefficients in both orientations and zero for all other pairs. Disjointness of pairs makes this simultaneous.

At this limit the cross equations at $\delta=0$ have identity matrix in the complementary variables supplied by $S_i$. Eliminate these variables for $\delta$ near zero. The remaining map on $\bigoplus K_i$ is $T_0$ at zero, and its first derivative on $P_0$ modulo $\operatorname{im}T_0$ is precisely the negative of the injective sum constructed above. A Schur complement about an invertible maximal minor of $T_0$ therefore has an $h_0$-minor with nonzero leading coefficient of order $h_0$. The augmented system is injective for some finite nonzero $\delta$; then choose finite nonzero $\tau$ and finally $\varepsilon$ preserving injectivity by nonzero minors. All added cross equations are now consequences of the true arms. Thus the original tangent conormal is zero.

The original affine tangent Jacobian has a nonzero $abc$-row minor of total degree at most $2abc$. Iterated univariate root counting gives nonvanishing on the product grid $\{0,\ldots,2abc\}$ in the actual factors. Those fixed factors precede the universal complex tensor, exactly as required by H3.

**Scope.** No finite sweep is used in this proof. The graph-incidence input was developed jointly with the companion bad-pair analysis; the distinguishing step here is joint output interpolation and its reuse after restricting donor coordinates. Equation (1) is a sufficient theorem only. It does not assert all H3, an unconditional Lean proof, or acceptance by Left to Solve.

## 7. Combination with the companion small-residual theorem

Using the same $k,d,L$ as in §1, assume the paper result of the companion *RECT-H3: removing the width restriction by a common-evaluation pole lift* (theorem and §§5–6): for $k\ge72$ it covers every $d\le k/3$, including nonpositive $d$. Combining that separate argument with this note proves, at the level of those two paper proofs,
\[
 \boxed{\quad k\ge294912,\qquad k^3\ge8192 L^2
       \quad\Longrightarrow\quad \text{the exact H3 witness exists}.\quad}
\]
Indeed choose $C=\max(6,L/k)$. These are precisely the first two inequalities of (1) for that choice. The ceiling forces $cd\le yL<cL$, so the two residual ranges exhaust the possibilities. In particular for each fixed $M\ge1$ **all** admissible dimensions with $c\le Ma$ and sufficiently large $a$ are covered by the combination. An explicit sufficient size is $a\ge (M+2)(8192[2(M+1)(M+2)]^2+1)$ by the estimates in §1. This corollary depends on the [companion small-residual proof](ALL_L_LOW_RESIDUAL.md); §§1–6 do not.

