# A genuine split evaluation in the first interior strip

**M.** Let $5\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $t=c-L$, $R=\lceil abc/(L+c)\rceil$, $E=ab-R$ and $\sigma=RL-cE$. We prove the full rank $abc$ of the sum of $R$ actual tangent spaces and the H3 grid conclusion under
$$ b\ge 200a,\qquad b/5\le t\le b/2-10a-80. \tag{1} $$
In particular the archived $b\ge40000a$ diagonal strip now reaches $b/2-10a-80$. The argument does not discard any small residue and works with zero slack and with five owners. It is not an unrestricted H3 proof.

The principal inputs at 3036d9ffe739d6f428cc646b8c8020516dc39e04 in Friedland/Workstreams/RECT-H3/2026-12-16 are G67-V/S (SPLIT_GLOBAL.md §2, genuine differences), SECTOR.md §§1–3 (isolated clusters and middle-column pooling), and the original normalized cubic-root theorem in the interior-switches-and-wide-diagonal package. We spell out the incidence argument anew: arbitrary independent local matrices are not presumed to lift.

## 1. Exact integer allocation

All owner indices are cyclic modulo $a$. Set $R=am+h$, $0\le h<a$, $D=2m-b$, $r=t/b$ and
$$
 u_i=\lfloor(i+1)h/a\rfloor-\lfloor ih/a\rfloor,\qquad
 M_i=m+u_i,\quad K_i=b-M_i,\quad d_i=M_i+M_{i+1}-b.
$$
Each source $i$ has a full receiver $i+1$ and two partial receivers $A=i+2,\ B=i+3$ (these letters are local to the source). Set
$$
 \ell_g=c-M_g-M_{g-1},\quad S_i=M_i d_i,\quad
 N_g=R-M_g-M_{g-1},\quad X_g=K_g\ell_g-N_g+\sigma_g ,
$$
where the integers $\sigma_g\in\{\lfloor\sigma/a\rfloor,\lceil\sigma/a\rceil\}$ sum to $\sigma$. Then $\sum S_i=\sum X_g$ by expansion. Put
$\mu=R/a,\ \delta=2\mu-b,\ \tau=c-2\mu,\ \kappa=b-\mu,\ e_i=M_i-\mu$.
We have
$$
 S_i=\mu\delta+\delta e_i+\mu(e_i+e_{i+1})+e_i(e_i+e_{i+1}),\qquad
 X_g=\mu\delta-\tau e_g-(\kappa-1)(e_g+e_{g-1})+e_g(e_g+e_{g-1})+\sigma_g-\sigma/a.
$$
Every cyclic interval has $|\sum e_i|\le1$. Thus $S_i-X_{i+2}$ has interval sums bounded by
$\delta+\tau+2\mu+2\kappa+5a\le2b+t+6a\le5.06m$.
Let $C_i$ be integer cyclic partial sums, $C_i-C_{i-1}=S_i-X_{i+2}$, with $|C_i|\le5.06m$. Because $u_i+u_{i+1}$ is either $\lfloor2h/a\rfloor$ or $\lceil2h/a\rceil$, put $j=\lfloor2h/a\rfloor$ and set
$$ y_i=\lfloor (D+j+1/2)m/2\rfloor+C_i+\lambda,\qquad 0\le\lambda\le a. $$
The following bounds hold:
$$
 \frac{bt}{2L+t}-2<D<\frac{bt}{2L+t}+\frac2a,\qquad
 D>.088b,\quad m\ge100a,\quad D\le m/3+.4,\quad m-3D\ge8a+63 .
 \tag{2}
$$
Indeed the first is critical rounding; for the second use $r\ge.2$, $2L\le2.01b$, $b\ge1000$. For the last bounds use $D<b r/(2+r)+.4$ and $m-3D=(b-5D)/2>b(1-2r)/(2+r)-1$. In particular $d_i\in[D,D+2]$ exceeds $a$, so among the $a+1$ choices of $\lambda$ we can avoid the one forbidden residue $y_i=0\bmod d_i$ for every $i$. Write
$$
 y_i=d_i p_{i,B}+r_{i,B},\quad 1\le r_{i,B}<d_i,\qquad
 p_{i,A}=M_i-1-p_{i,B},\quad r_{i,A}=d_i-r_{i,B}.
$$
Both regular counts $p_{i,g}$ differ from $m/2$ by at most 35: indeed
$|y_i/d_i-m/2|\le(5.31m+a+1)/D$ since $|d_i-D-j-1/2|\le1/2$, and the roundings for either $p$ cost at most one, so the bound 35 follows from $m/D=(b/D+1)/2$, $D>.088b$ and $b\ge1000$. The amounts sent to $B,A$ are $y_i,S_i-y_i$ respectively. The cyclic difference equation says precisely that each receiver gets $X_g$.

Here are all numerical margins used below. For any $g$, let $k_g=\lceil N_g/\ell_g\rceil$. For either group of $i$, of size $p$, at its designated target $g$:
$$
 1\le k_g\le6a,\qquad \ell_g\le p\le K_g,\qquad
 p\ge d_i+6a,\qquad
 p-\left\lceil\frac{p(d_i+1)}{\ell_g-2}\right\rceil\ge3 .
 \tag{3}
$$
In fact $rm-.5\le\ell_g\le rm+1.2a+1$ by substituting (2) in $\ell_g-rm=t-(1+r/2)D-rb/2+a-2-u_g-u_{g-1}$. Thus $N_g\le(a-2)(m+1)$ gives the first inequality, and $(1/2-r)m\ge5a+40$ gives $\ell_g\le m/2-35$. Both $p\le K_g$ (also true with *any* $g$) and $p\ge d_i+6a$ follow from $m\ge100a$, $a\ge5$, $D\le m/3+.4$. Finally
$\ell_g-2-(d_i+1)\ge t-2D+a-9\ge b r^2/(2+r)-.8+a-9\ge13$;
use $p\ge\ell_g$. Also, uniformly for all indices,
$$
 3(D+2)\le m,\qquad 2(D+2)+6a\le K_g,\qquad D\ge6a .
 \tag{4}
$$

## 2. One genuinely split label per owner

Work over $\mathbf C$. Write $U_i$ for independent generic $M_i$-planes in the middle space $\mathcal B$ of dimension $b$, $P_i:\mathcal B\to V_i$ for surjections with kernels $U_i$. For distinct $u,v$ set $D_{uv}=M_u+M_v-b\in[D,D+2]$. The common space $U_u\cap U_v$ has dimension $D_{uv}$. For a fixed $u$, intersections with any three distinct other owners are direct inside $U_u$, by (4): after fixing $U_u$, they are independent generic subspaces. We will also use triples of intersections with $U_g$ inside that space. All these conditions hold on a simultaneous nonempty open.

At source $i$ abbreviate $W=U_i\cap U_{i+1}$, $d=d_i$, and omit $i$ in the two assigned sizes $p_A,p_B,r_A,r_B$. Its labels are $p_A$ regular labels in group $A$, $p_B$ in group $B$, and one exceptional label $e$. Choose distinct constants $\lambda_A,\lambda_B,\lambda_e$, and set
$\alpha=1/(\lambda_A-\lambda_e),\ \beta=1/(\lambda_B-\lambda_e)$.
Choose an isomorphism $Z$ of $W$ onto a direct sum $Z_A\oplus Z_B$ where
$$
 Z_A\subset U_i\cap U_B,\quad \dim Z_A=r_A,\qquad
 Z_B\subset U_i\cap U_A,\quad \dim Z_B=r_B .
$$
Indeed $r_A,r_B\le d_i-1\le D_{iu}$ for $u=A,B$. With $\iota:W\hookrightarrow U_i$ put
$$
 A_W=\frac{Z-\beta\iota}{\alpha-\beta},\qquad
 B_W=\frac{\alpha\iota-Z}{\alpha-\beta}.
$$
These are embeddings with disjoint images and sum $\iota$, since $Z(W)$ is disjoint from $W$ and $\alpha,\beta$ are distinct and nonzero. Choose embeddings $T_A:W\to\mathbf C^{p_A}$, $T_B:W\to\mathbf C^{p_B}$. Take the ordered label basis $\Psi=[\Psi_A,\Psi_B,y_e]$ of $U_i$ with $\Psi_A T_A=A_W,\ \Psi_B T_B=B_W$, by extending an isomorphism on $2d$ dimensions. In particular
$$ \Psi^{-1}\iota(w)=(T_A w,T_B w,0). \tag{5} $$
No coordinate line is in this subspace because both embeddings are injective. Therefore no individual label projects to zero under $P_{i+1}$. The total family just constructed is irreducible, being given on open charts by independent Grassmannians, ordered bases, full rank embeddings and basis extensions (affine parameters with nonzero determinants). We take this family over a dense open of the original quotient maps; at different receivers we are allowed different witnesses in this single family.

For clarity, the genuine differences are as follows. Use first vectors $e_i+\delta' v_{il}$, middle columns $y_l=\Psi e_l$ and free third vectors $z_l$. Removing the $R$ radial directions with free third factor leaves $\bigoplus_g V_g\otimes\mathbf C^c$ at $\delta'=0$. At source $i$ the middle arm fills $V_i\otimes z_l$; ordinary rows are $P_g y_l\otimes z_l$ at $g\ne i$. Subtract the middle arm at $l$ in direction $y_j$ from the third arm at $j$ in direction $z_l$ and divide by $\delta'$. At $g$ the limiting component is $(v_{ij,g}-v_{il,g})P_g y_j\otimes z_l$. Use full slopes $s_l$ at $i+1$ and partial slopes $\theta v_{lg}$ at $g=A,B$, zero elsewhere. At $\theta=0$ the full differences and the ordinary row fill $V_{i+1}\otimes z_l$, since $P_{i+1}\Psi$ has rank $K_{i+1}$. For $w\in W$ write $w'=\Psi^{-1}\iota(w)$. Take the combination of differences with coefficients $w'_j/(s_j-s_l)$ for $j\ne l$, cancel its full component with the full ordinary row and divide by $\theta$. This yields at $g=A,B$ the components
$$
 \sum_{j\ne l} w'_j\frac{v_{jg}-v_{lg}}{s_j-s_l}P_g y_j\otimes z_l .
 \tag{6}
$$
There are $d$ independent coefficient choices at each $l$ after omitting that entry by (5). Only genuine rows have been used.

For $l$ regular in group $G$, take $s_l=\lambda_G+\eta u_l'$ with distinct $u_l'$ within each group, $v_{lG}=\eta v_l$, and the other partial slope zero. Take $s_e=\lambda_e$ and $v_{eA}=v_{eB}=1$. Let $\eta\to0$ last. For regular $l$, the exceptional column never contributes since $w'_e=0$, and the other regular group contributes zero in the limit. This leaves a genuine isolated cluster at $G$ with coefficient plane $T_G(W)$. At $e$ the limit at $g=A,B$ is exactly
$$
 -P_g(\alpha A_W+\beta B_W)(w)\otimes z_e=-P_g Z(w)\otimes z_e .
$$
The parts $Z_A,Z_B$ are supported only at $A,B$ respectively, with exact ranks $r_A,r_B$. This splits the one evaluation between two targets by actual kernel directions, not by counting fractions of labels. The remaining ordinary rows are of course still available at every exterior target. At $g$ the own and full incoming third vectors remove exactly $M_g+M_{g-1}$ slots on a nonempty open, leaving dimension $\ell_g$; every exterior third vector projects freely there.

## 3. Joint incidence over one receiver

Fix $g$, and abbreviate $P=P_g,\ V=V_g,\ K=K_g,\ \ell=\ell_g,\ k=k_g$. Its two active donors are $i=g-2$ and $j=g-3=i-1$. For each of them, say $u$, let $v=u+1$ be the full neighbor and $h'$ the other partial receiver distinct from $g$. We first prove that the following four subspaces of $V$ vary jointly dominantly over the product of the respective Grassmannians:
$$
 P(U_u\cap U_v),\quad P(U_u\cap U_{h'})\qquad (u=i,j).
 \tag{7}
$$
Their edges form a triangle on $j,i,i+1$ and the extra edge $i,i+3$. All four vertices are distinct and different from $g$, also when $a=5$.

Split $\mathcal B=V\oplus U_g$. For these vertices take
$U_u=\{(x,L_u x+t'):x\in V,\ t'\in T_u^0\}$ with $T_u^0\subset U_g$ of dimension $D_{ug}$. The three triangle subspaces $T_u^0$ are direct; the fourth can be chosen disjoint from its neighbor. Thus
$$ P(U_u\cap U_v)=\ker\big((L_u-L_v)\bmod (T_u^0+T_v^0)\big), $$
with quotient dimension $M_g-D_{ug}-D_{vg}=K-D_{uv}$. Prescribe general $D_{uv}$-planes as edge kernels in $V$. It suffices to realize the three triangle edge maps with these kernels, full row rank, and cyclic sum zero after projecting to $U_g$ modulo the sum of the three triangle subspaces. Let the latter quotient have dimension $c_0\ge0$. For each of the $c_0$ row coordinates choose a triple of covectors summing to zero, one in each prescribed annihilator. Projection of the space of such triples onto each annihilator is onto: the other two annihilators span $V^*$ by (4) and the general disjointness of their two kernel planes. A generic choice of $c_0$ triples therefore gives independent lists at each edge simultaneously, since $c_0\le K-D_{uv}$. Extend each list to a basis of the corresponding annihilator in the remaining quotient coordinates. Lift the edge maps to $U_g$; adjust their cyclic sum to zero by changing representatives in $T_u^0+T_v^0$ on each edge, possible since the sum of those spaces is the entire three-vertex sum. Integrate the differences to obtain $L_u$ on the triangle. The leaf edge is free. This proves the asserted dominance. Any further generic conditions on the original independent $U_u$ may be retained since restricting a dominant map on an irreducible family to a dense open preserves dominance.

For each active $u$ interchange $A,B$ and their coefficients if necessary, so $A=g$, $B=h'$. Use $p=p_A,\ \bar p=p_B,\ r'=r_A$ and an abstract $d$-space $W_0$. The following data may be taken generic and independent for both donors:
* $Y:\mathbf C^p\to V$, the projected regular columns assigned here;
* an embedding $T:W_0\to\mathbf C^p$ for this regular cluster;
* a rank $r'$ map $F:W_0\to V$ for the exceptional derivatives here;
* a vector $y'_e\in V$ for the exceptional ordinary row.

To see this, put $D_*=(F-(\alpha-\beta)YT)/\beta$. Its image has dimension $d$ and is disjoint from $\operatorname{im}F$ by (4), since $YT$ is generic. Choose a general $D_{u h'}$-plane containing $\operatorname{im}F$, disjoint from $\operatorname{im}D_*$. These latter two planes (the $d$-plane and the $D_{u h'}$-plane) form a general disjoint pair by $\mathrm{GL}(V)$ transitivity. The two donors' choices are independent. Hence by (7) we can realize both pairs with actual generic quotient maps. More explicitly the image in (7) contains an open by dominance and constructibility; our independent choices land in it generically. Identify $W_0$ with $W=U_u\cap U_v$ via the unique lift of $D_*$ by $P|_W$. Define the $Z_A$ component of $Z$ to be the lift of $F$ in $U_u\cap U_{h'}$; define the $Z_B$ component in $U_u\cap U_g$ by mapping $\ker F$ isomorphically to any $(d-r')$-plane there and killing a complement. Then $P A_W=Y T$ and $P B_W=G:=D_*-Y T$, also of rank $d$. We may choose $T_A=T$.

Take a small general middle $k$-plane $V_0\subset V$ common to all the donors. Choose a $\bar p$-plane containing $\operatorname{im}G+V_0$ with general supplement, using (3). Take its arbitrary general ordered basis $\bar Y$ for the other regular group's projection. Solve $\bar Y T_B=G$, giving an embedding. The matrix $[Y,\bar Y,y'_e]$ is surjective. Indeed
$\dim(\operatorname{im}Y+\operatorname{im}G)=\min(K,p+r')$ since adding $G$ to $Y$ is equivalent to adding $F$. The $k$ general directions of $V_0$ and the $\bar p-d-k$ general supplement directions, then $y'_e$, raise this dimension to
$\min(K,p+r'+\bar p-d+1)=K$, as $M_u-d=K_v\ge K-1$ and $r'\ge1$. To lift the whole basis $\Psi$ now, on the subspace $\operatorname{im}T_A\oplus\operatorname{im}T_B$ the prescribed isomorphism to $\operatorname{im} A_W\oplus\operatorname{im} B_W$ intertwines the two projections $[Y,\bar Y,y'_e]$ and $P|_{U_u}$. Such an isomorphism on a subspace extends to the entire spaces intertwining the projections: first extend its restriction on the intersections with the kernels to an isomorphism of the full kernels, then lift a basis of the complementary image. This gives the required active bases.

Every other exterior owner $u$ contributes only ordinary rows at $g$. It also needs its own incidence (5); it is **not** legitimate to assume all its columns freely projected. Here $g$ is not any of $u,u+1,u+2,u+3$. In $U_u$ the space $W+Z(W)$ of dimension $2d$ can be taken disjoint from $T_u^0=U_u\cap U_g$: for this owner alone, choose its $Z$ generically using only its three neighbors and then take $U_g$ general, applying $2d+D_{ug}\le M_u$. Thus each of these finitely many open conditions is feasible over generic quotient maps, also after (7). Take $V_0$ general so it misses the images $P(W+Z(W))$ by (4). For each basis vector of $V_0$, choose a lift in $U_u$ and a second lift obtained by adding a vector in $T_u^0$, these added vectors independent since $D_{ug}\ge k$. All $2k$ lifts are independent modulo $W+Z(W)$ by projection and the stated disjointness. Extend $\operatorname{im}A_W$ plus the first lifts and $\operatorname{im}B_W$ plus the second lifts to disjoint subspaces of dimensions $p_A,p_B$, possible by (3). Their projections both contain $V_0$. Take arbitrary general ordered bases of each, which induce the embeddings $T_A,T_B$ of (5), and any last basis vector $y_e$ independent of those groups. Hence all ordinary-only columns, including the other regular group of each active donor, are projected general basis vectors in spans containing $V_0$, or general single vectors. Their basis choices have no effect on the already prescribed active rows.

## 4. Achieving the actual simultaneous rank

At $g$ the two regular assigned clusters have $n_u=d_u+1$ tests per label, including the ordinary row. For any third dimension $\ell'\in\{\ell,\ell-1,\ell-2\}$ their combined rank in middle dimension $K$ or $K-k$ is the lesser of their total tests and the ambient dimension. Here are the details. For each cluster write $p n_u=q\ell'+s$, $0\le s<\ell'$. We have $q\ge n_u$ by $p\ge\ell$ and $p\ge\lceil p n_u/\ell'\rceil+3$ by (3). The cubic-root theorem with all $p$ labels used gives ranks $q\ell'$ on $q$ private middle columns and $p n_u$ on $q+1$ columns when $s>0$. The theorem's coefficient plane in the ones kernel suffices: a witness there proves a nonempty open for the unrestricted embedding $T$. A smaller cap on the number of private columns can be handled by projection. Allocate the private columns disjointly up to saturation. Otherwise, as in SECTOR §3, use one general direction in the remaining middle columns for each positive remainder. After projecting to the private columns the residual in that direction is an $s$-plane of the third space and can be moved arbitrarily by changing only the third labels of that cluster. With two clusters either the directions are independent or there is one remaining middle column, in which case two general residual planes give the lesser of their total size and $\ell'$. This proves the claimed rank by specialization and openness.

Each active exceptional label adds an independently general $(r'+1)$-plane of $V$ at its own third slot, using $F$ and $y'_e$. The same statement holds after projection away from $V_0$ since $K-k\ge d_u+1$. To check the rank modulo the regular rows, first add the *entire* middle space in either subset of the two exceptional slots. For $j'$ slots the quotient has third dimension $\ell-j'$; the preceding rank test applies there because all regular third labels are independent of the two slots. If the ambient middle dimension is $K'$ and the initial regular codimension is $c'$, the whole-slot increment is $\min(c',j' K')$. Hence the two prescribed independently general subplanes add dimensions up to the expected cap. For example, in the quotient let the two whole-slot images be $H_1,H_2$ of dimensions $\min(c',K')$, with sum of dimension $\min(c',2K')$. The general first subplane of size $s_1\le K'$ has image of dimension $\min(s_1,c')$ and modulo $H_2$ dimension $\min(s_1,\dim(H_1+H_2)-\dim H_2)$. The general second subplane of size $s_2\le K'$ therefore gives combined dimension $\min(c',s_1+s_2)$. This uses no independence of rows within a mixed slot beyond the proved flag realization.

In the original middle dimension $K$, let $H$ be the span so far. By allocation there are $K\ell+\sigma_g$ total available rows, and at most $N_g\le k\ell$ of them are ordinary-only rows not yet used. Thus the number of tests in $H$ is at least $(K-k)\ell$; their projected rank just proved gives
$$ H+V_0\otimes\mathbf C^\ell=V\otimes\mathbf C^\ell . $$
Every remaining ordinary-only ordered column can first specialize to an arbitrary vector in $V_0$, and its third label is free. Such products span $V_0\otimes\mathbf C^\ell$, so they can complete the rank one by one. This specialization is a nonzero minor test in the unconstrained column variables of the stated group spans, hence holds also on their ordered basis opens and with the last basis vectors independent. In particular the other regular group's basis $\bar Y$ at each active donor may be restored to a basis before solving for $T_B$; no rank assertion at a singular embedding is required.

This proves nonempty full rank opens at each target in the common irreducible family of §2. They hold simultaneously, and the limiting regular and split rows are individually supported at their assigned target. Reverse the three limits, in order $\eta,\theta,\delta'$, obtaining an actual full-rank critical tangent matrix. A nonzero full minor is an integer polynomial of degree at most $2abc$ in the point coordinates; coordinatewise interpolation on the standard H3 grid supplies an integer witness.

**Scope.** The proof removes packet divisibility and all critical-slack conditions in (1); it does not give simultaneous rank in the regime of two undersized clusters with $p<\ell$ and $2d>K$, nor a complete bound on all remaining middle ratios.
