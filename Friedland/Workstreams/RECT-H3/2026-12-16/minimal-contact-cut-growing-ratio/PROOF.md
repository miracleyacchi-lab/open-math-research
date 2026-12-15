# G69: minimal tensor-contact compression and the growing-ratio band without an aspect gate
2026-12-16 JST. Paper-level derivation from pinned genuine incidence identities. Not unrestricted H3, not independently reviewed or Lean checked.

## 0. Statements and notation

Strict rectangular H3: $4\le a\le b<c<(a-1)(b-1)$, $N=ab$, $L=a+b-2$, $r=R=\lceil abc/(L+c)\rceil$, $E=N-r=\lfloor abL/(L+c)\rfloor$, $Q=E/L$, $\sigma=rL-cE\ge0$. Work over C. The goal is actual full critical tangent rank $abc$ and the official integer-grid witness.

**G69-C (minimal tensor compression).** In the genuine generic-defect setup (definitions below), for a moving $Z$ with $J_i\subset Z^\perp\cap K_i^\perp$, let $z=\dim Z$, $g=\dim(Z\cap K_i)>0$, $w_Z=z-g$, $D_t=\dim\sum_{i=1}^t J_i$, and $m=\dim J_i>0$. Take the first positive integer $t$ with $tgm>zD_t$. If it exists and the selected-lift independence criterion in §2 holds, there is a nonzero old coefficient tuple with all old labels generically nonzero, own-kernel membership and common radial annihilation, whose span dimension $e$ satisfies
$$1\le e\le tm-D_t\le m+(t-1)m w_Z/z.$$
Furthermore $t\le \lfloor zH/(gm)\rfloor+1$ whenever the latter does not exceed $r$, where $H=\dim\sum J_i$. This uses full contact planes rather than one line at each label. Scalar nullity as a compression tool is credited to LINEAR_Q; the new point is the first tensor-deficiency cut and a dimension-only genuine selected-lift criterion.

**G69-S (all-support small-contact exclusion).** Along any sequence of strict long-third formats with $a\to\infty$, $Q\to\infty$, $Q=o(a)$ and $b/a\to\infty$, any genuinely defective subsequence must have $m/a\to\infty$. Thus, for each fixed $C$, the branch $m\le Ca$ is eventually impossible, including full third support $p=c$, without a bound on $Qb/a^2$. This is an asymptotic exclusion of a defect branch, not a standalone full-rank theorem.

**G69-G (full actual rank in a growing-ratio band).** For each fixed $0<\epsilon<1$ there is $A(\epsilon)$ such that all strict long-third formats with
$$a\ge A(\epsilon),\qquad Q^2\le(1-\epsilon)a$$
have surjective literal critical tangent map. No aspect bound on $b$, no divisibility, no parity, no fixed ratio-layer limit. The number $A(\epsilon)$ is not made explicit. This uses the prior bounded-Q theorem and already proved coefficient strip as well as the following genuinely new growing-Q argument. It is not the unrestricted long-third theorem.

## 1. Actual contact geometry and moving coefficient space

For a hypothetical generic defect of corank $\nu>0$, let $W$ be the annihilator of the independent marked radials $R_i=x_i\otimes y_i$ of dimension $E$. Identify $W^*$ with the radial quotient. The right annihilator is a general tensor $T:\mathbb C^c\to W$, $P=\operatorname{im}T$, $p=\dim P$, $P_i=P\cap K_i$, $s=\dim P_i$, $w=p-s$, where $K_i$ is the annihilator of the genuine pair tangent. The pair contact space $B_i=K_i^\perp\cap P^\perp$ has dimension $L-w$. Its Hessian radical $J_i$ has dimension $m=L-w-j$, with $j$ the restricted Hessian rank. The projective pair tangent embeds injectively into the radial quotient. On the symmetric generic defect bundle all ranks are constant on an open and independent of label choices. Since the true left dependence dimension $\nu+\sigma$ is positive, the contact lift identity implies $m>0$.

Put $S=\sum J_i$, $H=\dim S$, $Z=S^\perp\subset W$. For $p<c$, the contact identities give $H=E-p,Z=P$. For $p=c$ in the strict long branch, $s=c-w>1$ since $w\le L-m<L<c$; the full-support refinement gives $\sum B_i=S$. In both cases $B_i=K_i^\perp\cap Z^\perp$, $z=\dim Z=E-H$, $g=\dim Z_i=z-w$, and
$$H\le\frac{rm}{c-w}.$$
These are the genuine identities/upper bound of the pinned LINEAR_Q and G66-GROWING; no arbitrary auxiliary Grassmannian replacement is made here. Generic contact bundle and constant-rank Grassmann constructions are equivariant under label permutations. The actual moving-subspace radial correction MOVING_RADIAL applies to $Z$ and any selected tangent lifts in $B_i$.

In the sub-full support case the prior sharp movement inequality is
$$(r-w)(w+j)+\nu\le cp+w(d_k-p),\quad d_k\le E-L.$$
With $r=cQ+\sigma/L$, $p=s+w$, it implies
$$(c-w)s>w(r-c-d_k)\ge w(Q-1)(c-L)$$
when $w>0$ (true in the genuine nonzero defect; otherwise $P\subset\cap_i K_i=0$). In particular
$$s>w(Q-1)(1-L/c).$$
The prior exact contact bounds also give $H-m<c(Q-1)m/(c-w)$. The latter is not needed for the main new compression.

## 2. Generic independence of whole selected actual contact planes

Here is a useful sufficient criterion for any equivariant family of actual projective pair tangent subspaces $J_i$ of dimension $m$, even when those subspaces depend on ALL marked pairs. Suppose $2\le t\le\min(a,b,r)$, $m\le b-1$ and there is an integer $v\ge1$ such that
$$v(t-1)\le r-1,\qquad v(b-m-t+1)>m(b-1-m),\quad b-m-t+1>0.$$
Then the sum of the chosen ambient tangent lifts of the $t$ contact spaces is direct modulo the span of the $t$ selected radials (not necessarily direct modulo all $r$ radials).

Proof: For a fixed label $i$, the projected second velocities $\pi_2 J_i$ lie in $\mathbb C^b/\mathbb C y_i$ and have dimension at most $m$. For each prescribed set of $t-1$ other labels, their projected second marks span a generic $(t-1)$-plane in the $(b-1)$-space. Because dimensions of intersections are constant on a generic open and permutation-equivariant, if $\pi_2 J_i$ met one such plane nontrivially it would meet every such plane. Choose $v$ disjoint groups of $t-1$ labels. Their spans are independently general in the Grassmannian, conditional on the fixed $y_i$: the quotient maps of the freely generic second marks dominate independently the ordered Grassmannian products. Any unknown space of dimension at most $m$ meeting all the planes is contained in an $m$-plane meeting them. For a fixed $m$-plane the codimension of meeting one $(t-1)$-plane is at least $b-m-t+1$ (incidence with a line in the fixed plane). The $m$-plane has parameter dimension $m(b-1-m)$. The strict inequality excludes the existence of this single auxiliary $m$-plane for generic marked second factors. This is a condition on the actual marks alone, so it holds also on the dominating defect bundle. Hence every selected intersection is zero.

For a relation of selected ambient lifts modulo selected radials, project the ambient second space modulo the span of the selected $y_i$. The selected $x_i$ are independent for $t\le a$, and the radial and first-velocity terms vanish on the quotient. Therefore every second projective velocity belongs to the span of the other selected second marks modulo its own line and is zero by the just-proved intersection criterion. The remaining relation uses only first velocities multiplied by independent selected $y_i$ ($t\le b$). Each first projective velocity is then zero, so each selected $J_i$ vector is zero. This establishes the required directness. No assumption that the contact planes themselves are independently generic was made.

## 3. Proof of G69-C: first tensor-deficiency cut

For each $t$, let $D_t$ be the dimension of the actual sum of the first $t$ contact planes. All prescribed t-subsets have the same dimensions by symmetry; $D_t$ is nondecreasing, $D_1=m$, $D_t\le H$. If $t=\lfloor zH/(gm)\rfloor+1\le r$, then $tgm>zH\ge zD_t$. In particular the minimal such $t$ exists, and $t\ge2$ because $g\le z$ and $D_1=m$.

Take the genuine linear map
$$\bigoplus_{i=1}^t Z_i\otimes J_i\longrightarrow Z\otimes\sum_{i=1}^t J_i.$$
Its domain has dimension $tgm>zD_t$, so there is a nonzero kernel element. Choose bases $\beta_{i,\alpha}$ of the $J_i$. The kernel relation is $\sum G_{i,\alpha}\otimes\beta_{i,\alpha}=0$ with $G_{i,\alpha}\in Z_i$. Regard all $tm$ columns $\beta$ as one matrix of rank $D_t$ in any basis of their span, and the $G$'s as the columns of another matrix. Their product with the transpose of the beta matrix vanishes. Consequently the span dimension of the $G$'s is at most $tm-D_t$ (the coefficient map kills the $D_t$-dimensional image of the transposed beta matrix). Minimality gives $(t-1)gm\le zD_{t-1}\le zD_t$, hence
$$tm-D_t\le m+(t-1)m(1-g/z).$$

Lift the relation to actual ambient pair tangents $X_{i,\alpha}$; since its radial quotient vanishes, unique coefficients of the independent marked radials satisfy
$$\sum G_{i,\alpha}\otimes X_{i,\alpha}=\sum_{\ell=1}^r G'_\ell\otimes R_\ell.$$
MOVING_RADIAL puts each old coefficient $G'_\ell$ for $\ell>t$ in $Z\cap K_\ell$, and all coefficients lie in the span of the $G$'s by radial independence. At least one old coefficient is nonzero: otherwise evaluating each functional on $Z$ gives a selected relation modulo the selected radials, and §2 forces the original kernel element to vanish. On a constant-rank open, choose the kernel element generally in the vector bundle of nonzero kernels. This family dominates the generic base and retains permutation symmetry among old labels, even if the set of selected labels is fixed. Thus every old coefficient is generically nonzero, all vanish radially against the old marked pairs and are separately singular at their own pair. The old coefficient span $e$ is at most the rank of the original coefficient matrix, proving G69-C. No stationarity assumption, no common tangent u=0 exception, and no full-support exception are needed in this lemma.

## 4. Proof of G69-S

Suppose toward contradiction there is a sequence of genuine defects with $a\to\infty$, $Q\to\infty$, $Q=o(a)$, $b/a\to\infty$, $m\le Ca$, fixed $C$. All asymptotics below are uniform along this sequence. Since $E=QL$, the exact floor implies
$$ab/(Q+1/L)-L<c\le ab/Q-L.$$
Thus $L=(1+o(1))b$, $r=(1-o(1))ab$, $c=(1+o(1))ab/Q$, $L/c=o(1)$. The contact upper bound in §1 gives $H\le(1+o(1))Qm$. In particular $H/E=O(m/b)=o(1)$, $z=E-H=(1-o(1))E$, $w\le L$, so $g/z=1-w/z=1-O(1/Q)$ and $w/z\le(1+o(1))/Q$. This holds at both support types.

The minimal cut in §3 exists at
$$2\le t\le\lfloor zH/(gm)\rfloor+1\le(1+o(1))Q+1.$$
Consequently $t=o(a)$ and $t=o(b)$. Set $v=2m+1$. Since $m=O(a)=o(b)$, eventually $b-m-t+1>(b-1)/2$, and the strict incidence inequality of §2 follows. Also $v(t-1)=O_C(aQ)=o(ab)\le r-1$, so all §2 conditions hold. G69-C supplies an old tuple with
$$1\le e\le m+(t-1)m w/z\le(2+o(1))m=O_C(a).$$
The number of old labels $R_0=r-t=(1-o(1))ab$, and $N-R_0=E+t=(1+o(1))Qb$. Every nonzero matrix in their common radial annihilator has rank $(1-o(1))a$: for rank at most k, projective dimension at most $k(a+b-k)-1$ and each fixed nonzero form imposes one nonzero radial equation on each generic pair. If $k(a+b-k)\le R_0$ then no such form exists generically. Equivalently a nonzero form of rank k requires $(a-k)(b-k)<N-R_0$, bounding $a-k=O(Q)$ since $b/a\to\infty$.

Apply the genuine old-coefficient sequential incidence (LONG_RADIAL equation (3)); its proof requires exactly the symmetry, common radial annihilation, own singularity and nonzero tuple obtained above, not any restriction on the original support or selected-label count. In its notation let $f$ be first evaluation image dimension, $z_{\rm old}$ the additional row rank, $q=f+z_{\rm old}\le e+a=O_C(a)$, $k'$ the common rank of the old matrices, $M=\sum_{j=1}^a\min(j-1,k')$. Then
$$M(b-2q)\le(N-R_0)f+(N-R_0+a)z_{\rm old}+af(e-f).$$
Here $M=(1/2-o(1))a^2$, $q/b=o(1)$. The left is $(1/2-o(1))a^2b$, whereas the right is bounded by
$$(E+t+a)q+ae^2/4=O_C(Qab+a^3)=o(a^2b).$$
Contradiction. This proves G69-S, including $p=c$. This manuscript reuses the prior moving radial correction and sequential incidence, and explicitly avoids the old aspect upper bound in their final estimate.

## 5. Proof of G69-G

Fix $\epsilon\in(0,1)$, $\rho_0=1-\epsilon$. Suppose the claimed theorem fails for arbitrarily large $a$. Choose such a sequence. By the pinned bounded-Q no-aspect theorem in GRAPH_QUOTIENTS (§§3–4), no subsequence with bounded $Q$ is defective for arbitrarily large $a$; hence $Q\to\infty$. By the pinned ALL_RATIO coefficient theorem (apply it with any fixed margin giving cutoff at least 1), defects eventually have $Qb/a^2>1$. Then $b/a>a/Q\to\infty$ and $Q=o(a)$ because $Q^2\le\rho_0 a$. The preceding arithmetic gives $E/c=(1+o(1))Q^2/a\le(1+o(1))\rho_0<1$, so $p\le E<c$. Thus $Z=P$, $H=E-p$. The sharp movement bound in §1 gives $s/p\ge1-O(1/Q)$, and $H\le(1+o(1))Qm$.

Choose a fixed $C>1$ and $\eta>0$ with
$$\rho_0(1+\eta)/(1-1/C)<1.$$
This is possible for every $\rho_0<1$. By G69-S, eventually $m>Ca$. For the actual pure-second planes $U_i$ of dimension $B=b-1$ in $W^*$, put $M_2=\dim(S\cap U_i)$. The genuine identities from GRAPH_QUOTIENTS give $M_2\ge m-(a-1)>(1-1/C)m$, and $p-B+M_2\ge s$. Let
$$q=\lceil E/b\rceil=(1+o(1))Q,\quad k=\left\lceil (1+\eta)Q/(1-1/C)\right\rceil.$$
Then $q(1+k)\le a$ for all sufficiently large a by the strict margin, and $k\le r$. The actual graph quotient construction of GRAPH_QUOTIENTS §1 establishes that these $k$ pure-second planes can realize independently generic $B$-planes by actual radial products. Therefore its closed Schubert incidence inequality is necessary for the generic defect:
$$kM_2s\le kM_2(p-B+M_2)\le pH.$$
But the lower ratio satisfies
$$\frac{kM_2s}{pH}\ge (1+\eta)(1-o(1))>1.$$
Contradiction. This proves the asserted full-rank theorem for all sufficiently large $a$ depending only on $\epsilon$; the sequence argument establishes uniformity, not a claim about a specified finite numerical threshold.

The full tangent minor is an integer polynomial of total degree at most $2abc$ (each row/column entry of the literal rank-one tangent matrix is bilinear in two factor vectors). A nonzero such polynomial cannot vanish on all points of the Cartesian grid of $2abc+1$ distinct integer values for each coordinate, by successive univariate interpolation. Thus the official bounded grid witness follows from actual full rank, not a relaxation. No finite experiments support this asymptotic theorem.

## 6. Scope and next obstruction

The theorem covers unbounded growing ratios up to a fixed margin below $Q/\sqrt a=1$, at arbitrarily large aspect. It does not cover $Q^2/a$ approaching 1 without a fixed margin, $Q^2/a\ge1$, the general small first-axis range, or all other long-third formats. At high ratios outside this gate, G69-S still rules out bounded $m/a$ when $Q=o(a)$ and $b/a\to\infty$, but the present large-contact graph realization uses about $Q^2$ first-coordinate rows and cannot simply be asserted beyond its row budget. Upgrade of the actual large-contact incidence or another global tangent construction is required. Full H3 and Lean/official acceptance remain open.
