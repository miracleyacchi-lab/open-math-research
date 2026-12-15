# The lower flank of the integer-two seam

**M.** In the strict H3 range $5\le a\le b<c<(a-1)(b-1)$ put $L=a+b-2$, $t=c-L$, $R=\lceil abc/(L+c)\rceil$, $E=ab-R$, $\sigma=RL-cE$. We prove full tangent rank $abc$ and the H3 grid witness under
$$ b\ge 10000a,\qquad t\ge b-15a-240,\qquad c<2b . \tag{1} $$
Together with the fifth-width, mixed and repeated-eigenslot theorems this gives **all** $L<c<2b$ at $b\ge40000a$. No integer ray is used in proving (1). The ordinary completion below is a symmetric submodularity version of the regular-permutation principle in the companion integer-centred proof. Unlike independent-slot completion it works even when the foreground is not a direct sum by third slots.

## 1. Parameters and integer gates

Use the balanced $M_i=m+u_i$ and all notation of §2 of the repeated-eigenslot proof, modulo $a$. In particular $K_i=b-M_i$, $d_i=M_i+M_{i+1}-b$, full receiver $i+1$, primary $i+2$, secondary $i+3$, $D=2m-b$, $\ell_g=c-M_g-M_{g-1}$, $N_g=R-M_g-M_{g-1}$, $S_i=M_i d_i$, $X_g=K_g\ell_g-N_g+\sigma_g$, with $\sum_g\sigma_g=\sigma$ and each $\sigma_g$ within one of its mean. Set
$$ \bar K=E/a,\qquad \Delta=3\bar K-b . $$
As $E=\lfloor abL/(L+c)\rfloor$,
$$
 \frac{b(2a-3)}{3b+a-3}-\frac3a<\Delta
 \le\frac{b(16a+238)}{3b-13a-244}\le22a . \tag{2}
$$
The left bound is $>2$ if $a\ge6$. For $a=5$ it exceeds $1.7$, so the only value below 2 is $1.8$. In that case $3E-5b=9$, forcing $3\mid b$ and $\bar K=b/3+.6$; each adjacent pair of $K_i$ sums to at least $2b/3+1$ by balance. In every case the primary and secondary have room at every source:
$$
 1\le K_{i+2}-d_i\le23a,\qquad
 1\le K_{i+3}-d_i\le23a. \tag{3}
$$
Indeed the first difference is the sum of three consecutive $K$'s minus $b$, within one of $\Delta$. The second differs by at most one more and the borderline $a=5$ case was just checked using the adjacent pair. Also $D>.331b$ by $D>bt/(2L+t)-2$, or from $D\ge b-2\bar K-2$ and (2).

Take the cyclic sums $C_i-C_{i-1}=S_i-X_{i+2}$ from the mixed proof §1, with range at most $2b+t+6a$. As in the repeated proof put $y_i=C_i-\min C+\lambda$, now with $0\le\lambda\le20a$. We can avoid the residues $0,\ldots,19$ modulo $d_i$ for every $i$ because $D>20a$. Thus
$$ y_i=q_i d_i+r_i,\quad 0\le q_i\le10,\quad20\le r_i<d_i,\qquad p_i=M_i-q_i-1 , $$
using $y_i\le3b+26a$. Keep $p_i$ core labels, one mixed label and $q_i$ whole exceptional labels as in the repeated proof. The total derivative delivery at every $g$ is exactly $X_g$.

Fix $g$, denote $K=K_g,\ \ell=\ell_g,\ i=g-2,\ j=g-3,\ p=p_i,\ q=q_j,\ n=d_i+1$, and let
$$ \delta=N_g-p-q-2-\sigma_g . $$
Since $K\ge b/3-1$, $2K-22a-3\le M_u\le2K+3$ for all $u$, and $\sigma_g\le9(K+1)/a+2$, we have
$$
 \delta\ \ge\ (a-3)(2K-23a)-11-9(K+1)/a-2
 \ \ge\ \max\{ (a-3)K,\ 2K+230a+50\}. \tag{4}
$$
For the first estimate, $N_g$ contains $M_i$ and $a-3$ other counts and $M_i-p\ge1$. For the second use $(2-9/a)K\ge .2K$ at $a=5$, $K\ge3333a-1$, and $(a-3)\ge2$. We also have
$$ p\ge K+5,\qquad \ell-q-1\ge .9K,\qquad p+1\le(5/2)(\ell-q-1). \tag{5} $$
Indeed $\ell\ge2b-14a-242-4K-6\ge 2K-58a-254$ by (1) and $b\ge3K-22a-3$.

## 2. Incidence with only a partially disjoint plane

Use the genuine singular-secondary construction of the repeated-eigenslot proof §3. We record the precise changes to its domain. At each owner $u$ write $d=d_u,p'=p_u$ and use a $d$-plane $W$ in the $p'$ core coordinates and a $(d-r_u)$-plane $W'\subset W$. Define $D_*,D_0$ on the core exactly as there, by the two distinct Cauchy denominators. We now need only
$$ W\cap D_*W'=0,\qquad D_0W\cap D_*W'=0 . \tag{6} $$
In fact $p'-d=K_{u+1}-q_u-1$, and (3) gives $p'\ge2d-r_u$ since $r_u\ge20$. To see the two opens in (6), choose $W'$ spanned by sums on $d-r_u$ disjoint pairs, and complete $W$ by $r_u$ further coordinate vectors. The two-coordinate Cauchy determinants prove both claims. Perturb so no coordinate line is in $W$. No assertion that $W,D_0W,D_*W$ are pairwise disjoint is needed.

Let $U_u$ be the general own middle planes of dimension $M_u$, and $P_u$ the quotient maps. The physical planes $U_u\cap U_{u+1}, U_u\cap U_{u+3}$ are disjoint for general data since $d\le K_{u+3}$. Choose a label basis $\Psi$ carrying $W$ to the first and $D_*W'$ into the second. Impose rank $r_u$ on $P_{u+3}\Psi D_*W$ and rank $d$ on $P_{u+3}\Psi D_0W$. Indeed a general inverse image of the second plane containing $D_*W'$ misses $W$ and $D_0W$ by (6) and intersects $D_*W$ exactly in $D_*W'$; its dimension is $M_u-K_{u+3}\ge d-1$. The original irreducible family of marked subspace maps and extensions thus applies with (6). Importantly, the exceptional columns in $\Psi$ are free independent basis extensions: these conditions use only core coordinates.

At the fixed target the projected primary core columns, the mixed ordinary column, coefficients, slopes and primary velocities can be prescribed generally. As in §4 of the repeated proof, fixing $P_g,U_i$ first, one takes an arbitrary general $\Psi_i$ and a general second inverse-image plane subject to (6); the images of the two marked planes are a general disjoint pair by basis transitivity and can be extended to $U_{i+1},U_{i+3}$. At the secondary source $j$ the actual whole slots have individual dimension $d_j+1$, and the mixed slot $r_j+1$, since (3) leaves room for their independent exceptional ordinary columns. No relative position of those slots is required. All the other source conditions are feasible over general quotient maps, as just checked. For the background later, the projected core at $j$ spans $V_g$: in label coordinates the inverse-image kernel is a general plane containing $D_*W'$, and $p_j-(d_j-r_j)=K_{j+1}-q_j-1+r_j\ge K_g$. Thus its quotient on the core is surjective. At every other exterior owner $u\ne i,j$, $P_g$ is independent of its three defining maps (own, full and secondary). The general projected core spans $V_g$ since $p_u\ge K_g$. These marginal rank opens all intersect on the one irreducible family.

The actual radial, partial, singular-secondary and whole-slope limits are unchanged. At the primary the core labels have $n$ tests each, its mixed label has $n-r_i$ tests including the ordinary row. At the secondary the counted derivatives are exactly those just described, with their own third vectors. These are genuinely target-separated tests by the repeated proof §3, which uses only the ranks and supports just verified.

## 3. Project away whole incoming slots

Let $H$ comprise the $p$ primary core groups and primary mixed group, plus $q$ secondary whole groups and the secondary mixed group, including each corresponding ordinary row. Its intended size is
$$ h=(p+1)n-r_i+q(d_j+1)+r_j+1=K\ell-\delta . $$
For a witness, enlarge all $q+1$ secondary third slots to full middle spaces, then project away these distinct third slots. The remaining third dimension is $\ell'=\ell-q-1$. The enlarged primary count fits, because
$$
 K\ell'-(p+1)n
 =\delta-r_i-q(K-d_j-1)-(K-r_j-1)\ge 0
$$
by (3)–(4). The core together with one enlarged external evaluation attains full row rank $(p+1)n$ there. If $p+1\le\ell'$, use independent slots and individual rank $n\le K$. For the latter take linear primary velocity and a general $W$ with ordinary columns transverse to its image. If $p+1>\ell'$, necessarily $K>n$ and we use §1 of the repeated-eigenslot proof with no common labels. The condition $p-\ell'\ge3q_{\rm common}+1$ in that lemma was used only for repeated labels; here even $p=\ell'$ is allowed because $P'=p+1>\ell'$ and no repetition is required. Its marker budget and upper length gate hold by (5). The coefficient markers involve only the core and allow the external ordinary column as in that proof. Restriction to $W'$ at the mixed evaluation preserves independence. This proves independence modulo the enlarged incoming slots, hence also modulo the actual smaller incoming slots; those have their own full indicated dimensions individually in distinct third positions. We obtain $\dim H=h$. No enlarged rows were counted.

## 4. Symmetric ordinary completion without tagged primary slots

After $H$ there are $a-3$ lists of regular background labels, the cores of all exterior donors except $i$. They include $j$. The remaining uncounted labels, including $q_i$ at the primary, have free exceptional ordinary columns. At the fixed target **all** uncounted third vectors are free and unused by $H$. The common secondary derivative test involving its own core uses only the middle columns and slopes of that core, not its third labels.

Each regular background list spans $V_g$ by §2. A simultaneous permutation of its core labels (including slopes and coefficient coordinates) preserves $H$ as a space. This is immediate for an ordinary-only source; for $j$, both projected spaces $P_g\Psi D_*W$ and $P_g\Psi D_0W$ are invariant under this relabeling. Because the parameter family is irreducible, for each such list, on a simultaneous nonempty open, the rank increment
$$ f(s)=\dim(H+Y_S\otimes\mathbf C^\ell)-\dim H $$
depends only on the cardinality $s$ of the selected subset $S$ of that list. Here $Y_S$ is the span of its projected columns. Indeed each subset has a generic rank, and the ranks coincide by symmetry. The same argument for the projected columns themselves gives $\dim Y_S=\min(K,s)$ since the full list spans. In particular $f(0)=0$ and $f(K)=\delta$. The sequence $f$ is concave by submodularity: take two $s$-subsets meeting in $s-1$ labels and apply the dimension inequality for the two sums with $H$, whose intersection contains the smaller sum. Thus $f(s)\ge\delta\min(1,s/K)$.

For a subset across all the regular lists, let $s$ be the largest count in any one list. Its joint increment is at least $\delta$ if $s\ge K$, and otherwise at least $\delta s/K\ge (a-3)s$ by (4), hence at least its number of labels. By the independent-representatives argument in the repeated-eigenslot proof §5, actual free third vectors therefore realize the lesser of their number and $\delta$ in the quotient by $H$ (discard any excess labels before using the argument). Finally every remaining exceptional ordinary column can project generally and independently in $V_g$ because its basis extension at its owner is free and $P_g$ is onto on that owner. These vectors do not enter $H$ or the regular rows. Their products with general third vectors add one dimension each until saturation. The number of all remaining ordinary labels is $N_g-p-q-2=\delta+\sigma_g$, so this suffices.

All target rank opens hold together by irreducibility. Lifting through the genuine ordered perturbations yields full tangent rank $abc$ and the nonzero minor gives the bounded integer witness by the usual grid interpolation. This proves (1); no smaller-width or unrestricted conclusion is inferred here.
