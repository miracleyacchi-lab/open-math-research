# Common contact kernels and a strengthened all-rank movement test

Work over the complex numbers with the preceding contact-lift notation. This extends [LIFTS.md](LIFTS.md) and uses only its tangent-sum setup and rank-tangent dimension calculation. Write $t=\nu$, $X=(A\otimes B)^*$, $w=p-s$, $d_k=k(L-k)-r+1$, $J_i=\operatorname{rad}(H_{F_i}|_{B_i})$, $j=\operatorname{rank}(H_{F_i}|_{B_i})$, $m=L-w-j$. All assertions concern a general point of the hypothetical generic defect bundle.

## The common radical

$$
J_i=\bigcap_{G\in P_i}\operatorname{rad}(H_G|_{B_i}).
$$

In particular the left side does not depend on which general member of $P_i$ plays the role of $F_i$. To prove this, write the incidence equations for the trilinear form $T:C\to X$ as
$$
 (Tz)(R_i)=0\quad(z\in C),\qquad (Tz_i)(dR_i(\cdot))=0 .
$$
The total space is a vector bundle on the generic base where this linear system has constant rank. Any solution of the linearized system is a tangent vector there, hence is realized by a local analytic arc. This follows also by solving for the pivot variables and using the remaining variables and base points as smooth coordinates. Work on the further open where $p,s,k$ are fixed, so every such arc has differentiable spans and intersections.

The linearized equations for $E=\dot T$ (in this paragraph only), pair velocities $\eta_i$ and third-factor velocities $v_i$ are
$$
 (Ez)(R_i)+(Tz)(dR_i(\eta_i))=0,\qquad
 (Ez_i+Tv_i)(dR_i(\cdot))+H_{F_i}(\eta_i,\cdot)=0 .
$$
Take $E=0$, a single $\eta_i\in J_i$, and zero velocities elsewhere. The last term kills $B_i$, so it is cancelled by a suitable $Tv_i\in P$. Along the corresponding arc, any $G\in P_i$ extends to $G(\epsilon)\in P_i(\epsilon)$, with $\dot G\in P$ because $\dot T=0$. Differentiating singularity gives $H_G(\eta_i,u)=0$ for $u\in B_i$, proving the claim.

## Exact movement with contact

Let $\mathcal U_J$ be the maps $U:P\to W/P$ satisfying $\langle U(F_i),J_i\rangle=0$ for all $i$. Each such map is realized by an incidence tangent vector with $\dot T=\widetilde U T$, where $\widetilde U:P\to W$ is any linear lift of $U$. Take $\eta_i\in B_i$ solving
$$
 H_{F_i}(\eta_i,\cdot)|_{B_i}=-(\widetilde U F_i)(dR_i(\cdot))|_{B_i}.
$$
Solvability is exactly the stated orthogonality. Choose $v_i$ to cancel the remaining covector on the entire pair tangent space, as above. The radial identities hold because $\dot T(C)\subseteq W$ and $\eta_i\in B_i$. For $G\in P_i$ along this arc one has $\dot G\bmod P=U(G)$. Differentiate singularity on $J_i$: the Hessian term vanishes by the common radical. Thus $U(P_i)$ annihilates $J_i$, proving
$$
\sum_i F_i\otimes J_i=\sum_i P_i\otimes J_i .
$$
Here $F_i$ in the sum stands for its line. The space $\mathcal U_J$ surjects onto $\bigoplus_i(B_i/J_i)^*$ by evaluation of $U(F_i)$ on $B_i$. Indeed prescribe arbitrary $\eta_i\in B_i$ realizing the desired covectors through $-H_{F_i}|_{B_i}$, and extend $T$ as the pairs move, with $z_i$ fixed. Then $\dot T(C)\subseteq W$ by the radial equation, and $\dot T(\ker T)\subseteq P$ by constant rank, so modulo $P$ this gives some $UT$. The second linearized equation gives exactly the prescribed evaluations. The kernel of this evaluation is the former $\mathcal U_B$ of [the movement theorem](../uniform-gale-rank-four-exclusion/HIGHER_RANK.md) of dimension $\nu+hp-rs$. Consequently
$$
 \dim\mathcal U_J=\nu+hp-rs+rj .
$$
This also independently recovers the contact dimension identity.

## A simultaneous test, including $p=c$

The image of $U\mapsto U(F_i)$ on $\mathcal U_J$ has dimension at most $d_k-s+j$. Indeed its projection to $B_i^*$ has dimension $j$. If this projection vanishes, use the above realization with $\eta_i=0$ (at that label). Then $\dot F_i=\widetilde U F_i+Tv_i\in K_i\cap T_{F_i}\mathcal D_k$ since the pair is stationary and matrix rank constant, and represents $U(F_i)$. This space has dimension $d_k$ by the projected incidence calculation; its intersection with $P$ is $P_i$ since every member of $P_i$ is tangent to the rank locus. The latter follows directly by varying $z_i$ so $Tv_i\in P_i$ and keeping $T$ and all pairs fixed.

If $p<c$, take $w=p-s$ labels spanning $A'\subset P$. Restriction to $A'$ is injective on $\mathcal U_J$. Indeed if $U$ vanishes on $A'$, for every outside label $P_i\to P/A'$ is surjective by generic label symmetry, so $U(P)$ kills every outside $J_i$. There are at least $h+1$ of them, spanning $P^\perp$ by the contact-lift proof. If $p=c$, use any $p$ labels instead. Writing $n=w$ if $p<c$ and $n=p$ if $p=c$, one obtains
$$
 \boxed{\ \nu+hp-rs+(r-n)j\le n(d_k-s).\ }
$$
Equivalently, if $p<c$ this is $(r-w)(w+j)+\nu\le cp+w(d_k-p)$, and if $p=c$ it is $h\,m\ge \nu+\sigma+p(a-1-k)(b-1-k)$. These tests hold without a fixed bound on $p$ but do not alone prove absence of every possible defect.

## Consequences not tied to any fixed rank

Put $\lambda=\operatorname{rank}(D_i|_{\ker H_{F_i}})$, where this kernel is taken on the whole pair tangent space. Since $H_{F_i}$ has rank $2k$, the image of $B_i$ in its nondegenerate quotient has dimension $2k-w+\lambda$. A subspace of codimension $w-\lambda$ in a nondegenerate symmetric space has radical of dimension at most that codimension. Consequently
$$
 j\ge 2\max(0,k+\lambda-w).
$$
When $k=a-1$, the Hessian kernel consists of the variations of the second factor inside $\ker F_i/\langle y_i\rangle$. The left kernel of $F_i$ is $\langle x_i\rangle$, so $\lambda$ equals the complementary-block rank $\ell$ of the earlier incidence work.

Whenever $h\ge d_k$, **at every $p$** one necessarily has
$$
 j\le s-1,\qquad
 p\ge k+\lambda+1,\qquad
 s\le 2(p-k-\lambda)-1 .
$$
Indeed for $p<c$ the new test reads $(r-w)(s-j)\ge\nu+ph-wd_k>0$. For $p=c$ the analogous inequality is $h(s-j)\ge\nu+p(h-d_k)>0$. Combine $j\le s-1$ with $j\ge 2(k+\lambda-w)$ and $w=p-s$. This applies in particular to every $c\ge L$, since
$$
 h-d=2r-ab+L-c\ \ge\
 \frac{(c-L)(ab-L-c)}{L+c}\ge0,\quad
 d-d_k=(a-1-k)(b-1-k)\ge0.
$$
The last inequality in the first display uses the strict rectangular upper bound $c<(a-1)(b-1)=ab-L-1$. In particular if $c\ge L$ and $k=a-1$, then $p\ge a+\ell$. Also, throughout $h\ge d_k$, any $s=1$ forces $j=0$; if $p<c$ it additionally forces $(p-1)(h-d_k+1)\le c-1$.

## Contact projection detects bounded matrix spaces

There is a useful improvement when the entire $P$ is not contained in the rank-at-most-$k$ variety. Consider the projection from the smooth generic incidence bundle of configurations and $T$ to the ambient space of $T$. At a general point the differential has its maximum rank on that bundle, so is constant rank on a neighborhood. Consequently the fiber with $T$ fixed is smooth there, and all its tangent vectors integrate in that fiber. In particular at one label, keeping other velocities zero, we may prescribe
$$
 \eta\in J_i,\qquad G=Tv_i\in P,\qquad
 H_{F_i}(\eta,\cdot)+D_i^*G=0.
$$
These are tangents with $\dot T=0$ as already proved. The pairs $(\eta,G)$ have dimension $m+s$ since $\ker D_i^*=P_i$. The kernel on projecting to $G$ has dimension $\dim(\ker H_{F_i}\cap B_i)=L-2k-\lambda$. Thus the map on the fixed-$T$ fiber sending a configuration to $Tz_i\in P$ has differential rank at least
$$
 \rho=p+2k+\lambda-2w-j .
$$
Its image stays inside the rank-at-most-$k$ locus of the fixed space $P$, because the generic incidence ranks are constant on the chosen open. Therefore this rank locus has dimension at least $\rho$ (one can project further onto independent differential coordinates and use the submersion theorem). Its tangent space at $F_i$ also has codimension $\ell$ when using the restricted minors as equations. For noncontained $P$ it follows that
$$
 2w+j\ge 2k+\lambda+\max(1,\ell).
$$
In particular when $h\ge d_k$ and $P$ is noncontained,
$$
 s\le 2(p-k)-1-\lambda-\max(1,\ell),\qquad p\ge k+2 .
$$
The case $p=k+1$ in this range therefore forces the entire space $P$ to have rank at most $k$.
