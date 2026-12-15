# Two free offsets in the shared-projection construction: the five- and six-row cases

**M.** In the strict long-third range write
$$
 n=a-2,\qquad f=E-L,\qquad d=E-b=f+n,\qquad \delta=d/b.
$$
For $a=5,6$ and $b\ge3d$ the actual critical tangent rank is full, hence there is an official bounded integer-grid witness. Together with SHARED_SPINE this gives **every $a\ge5$, $\delta\le1/3$, without a width condition**. We use the width-free upper theorem for $b\ge(a-1)f$, the small-$f$ closure and AXIS_SUM, and the proper-support motion and scalar Schubert inequalities of FULL_MULTIBATCH §4 and SHARED_SPINE §§2–3.

## 1. A strengthened genuine full-tangent test

Let $f>0$. Use $n$ batches of marked labels of sizes $t_1,\dots,t_n\ge1$. Put $k=\sum t_g$, $b_0=b-k$ and $r_g=(d+t_g f-b_0)_+$. The following are sufficient for the full $k$-tuple dominance of SHARED_SPINE §1:
$$
 b_0\ge2d,\qquad t_g f\le b_0,\qquad
 2r_g\le t_g f,\qquad \sum_{g\ne h}r_g\le2d\quad(\text{each }h).      \tag{1}
$$
The differences are that the core pencil is prescribed only on its required $f$-subplanes, and that the scalar extension uses two new freely varying $D$-components.

Write $Y=Y_0\oplus \langle y_j:1\le j\le k\rangle$ with $\dim Y_0=b_0$ and let the quotient target be $V=V_0\oplus\langle s_j:1\le j\le k\rangle$, where $V_0=Y_0\oplus D$, $\dim D=d$. The core row $F_0$ includes $Y_0$ in $V_0$. The desired annihilators are $f$-planes $K_i\subset V^*$; take arbitrary general restrictions $\bar K_i\subset V_0^*$, with arbitrary graph lifts to the $s_j$ directions. There is no restriction that a graph lift vanish on its own label. A bar on a covector denotes restriction to $V_0$ and a hat restriction to $Y_0$.

### The core pencils

Fix a surjection $P:Y_0\to D$. Use the $n$ principal first rows $p_1=1$, $p_g=g+1$ for $g\ge2$, and companion row 2. On $Y_0$ require
$$
      F_{p_g}=(A_g,P),\qquad F_2=(B,P).
$$
For distinct fixed scalars $\lambda_i$ in each batch, let
$$
 \bar H_i=\operatorname{Ann}\big((F_{p_g}-\lambda_iF_0)Y_0\big)
                              \subset V_0^* .
$$
We may prescribe generic $\bar K_i\subset\bar H_i$ jointly, with every $\bar H_i$ of dimension $d$, its restriction $C_i=\widehat H_i$ injective and disjoint from $\operatorname{row}P$, and with the core kernel having a genuine radial basis.

Here are details justifying these freedoms. The balanced rectangular shifts of FULL_MULTIBATCH §2 have $d$ lengths $h_v$ summing to $b_0$ and differing by at most one. Every length is at least two. These shifts form an open orbit of the single map $F=(A,P)$ under the action $F\mapsto T F(T|_{Y_0})^{-1}$ of invertible $T$ preserving $Y_0$. Indeed the group has dimension $b_0^2+b_0d+d^2$. The stabilizer is the invertible open in the linear endomorphisms preserving both arrows (inclusion and shift). Between source and target blocks of lengths $h,h'$ a homomorphism has dimension $(h'-h+1)_+$: its first domain column determines the others by successive shifts and must be supported on the first $h'-h+1$ coordinates so those shifts stay inside the target domain. The output map is then determined as well. Summing gives $d^2$ by balance. Thus the orbit has full dimension in $\operatorname{Hom}(Y_0,V_0)$ and is open (or use constructibility and translate an open subset). This open meets every fixed onto-$P$ fibre because the domain changes position the surjection arbitrarily, and is dense there. In the first row pair take the companion of the balanced shifts with the last coefficient $\eta_{h_v}=1$ in every block, maintaining consecutive inequalities for both coefficient lists. Its $D$ component is then the same $P$ as the shift. Common changes preserve this equality and the companion radial basis. For each extra principal row a simple spectrum of $A_g-A_1$ gives all additional core radials as in SHARED_SPINE §1.

For any batch choose restricted $f$-planes with jointly direct hats. For $(\zeta,\theta)\in\bar K_i$ impose
$$
                       \zeta A_g=\lambda_i\zeta-\theta P .
$$
The incidence is an affine bundle over those tuples by $t_g f\le b_0$. Its open of balanced-shift orbit pencils is nonempty: in the balanced witness the restricted annihilators for any $u$ of the distinct parameters span $\sum_v\min(u,h_v)=\min(ud,b_0)$ by Vandermonde. Thus one can select $f$ independent vectors at each parameter, jointly independent on restriction, by the linear independent-representatives lemma (make $f$ copies of each subspace). The same witness has $C_i\cap\operatorname{row}P=0$ since every block has length at least two. These properties are open. Conversely every balanced-orbit pencil admits these choices by the same construction. Consequently the incidence dominates both the tuples and the matrix open, so the separate batches can also impose all simple-spectrum conditions together. Crucially the batches are independent over fixed $P$.

### Scalar offsets and actual radial products

For a scalar label $j$ in batch $h$ choose
$$
       F_0y_j=s_j+z,\qquad F_{p_h}y_j=\lambda_j(s_j+z),
                   \qquad z=(z_Y,z_D)\in V_0 .                \tag{2}
$$
We will require every $K_i$ of batch $h$ to annihilate $s_j+z$. By directness of the hats this has a solution $z_Y=z_*+Tz_D$ for **arbitrary** $z_D\in D$, with $z_*,T$ depending only on batch $h$. For every other nonzero row, namely the companion 2 and all $p_g$ for $g\ne h$, choose distinct generic numbers $\mu_l$ avoiding the pencil parameters and set
$$
                F_l y_j=\mu_l(s_j+z)+(u_l,v),
                  \qquad u_l\in Y_0,\quad v\in D.            \tag{3}
$$
The same $v$ is used for all these rows at this scalar label. For the $a-2$ such rows fix a basis $g_l$ of the annihilator of $\bar K_j$ in $\bar H_j^*$. Require
$$
       \phi(u_l,v)=g_l(\phi) \qquad(\phi\in\bar H_j).          \tag{4}
$$

The companion can satisfy (4) for any $v$ by taking
$(u_2,v)=(F_2-\mu_2 F_0)w$ for $w\in Y_0$: prescribe $Pw=v$ and the $d$ tests (4) together, possible for general $\mu_2$ by the leading coefficient using $C_j\cap\operatorname{row}P=0$. This gives the genuine radial $(e_2-\mu_2 e_0)\otimes(y_j-w)$. For each other principal $p_g$ the difference of (3) with the companion prescription, after subtracting $(\mu_{p_g}-\mu_2)F_0 y_j$, has only a $Y_0$ component. On the core the corresponding difference is $A_g-B-(\mu_{p_g}-\mu_2)I$, invertible for general scalars. Thus any such $u_{p_g}$ gives a radial
$$
 (e_{p_g}-e_2-(\mu_{p_g}-\mu_2)e_0)\otimes(y_j-w_g)
$$
by solving for $w_g\in Y_0$. Together with the own marked product $(e_{p_h}-\lambda_j e_0)\otimes y_j$ these are $a-1$ independent new radials modulo the core, as seen from their distinct principal pivots and companion pivot. Each scalar label adds one quotient dimension, so the resulting radial basis has exactly $ab-E$ elements.

### Simultaneous solvability of all scalar restrictions

For $g\ne h$ we still need
$$
 \bar\psi(u_{p_g},v)=(\lambda_i-\mu_{p_g})
                \big(\psi(s_j)+\bar\psi(z)\big)
            \quad(\psi\in K_i,\ i\text{ in batch }g).          \tag{5}
$$
Together (4) and (5) are equations in the one $Y_0$-vector $u_{p_g}$. Put $A'_g=\bigoplus_{i\in g}\widehat K_i$ and let $\Lambda_g$ act by $\lambda_i-\mu_{p_g}$ on its $i$-th summand. Write $\Theta_g:A'_g\to D^*$ for the graph of the lifted restrictions $\bar K_i$ and $\Theta_j^H:C_j\to D^*$ for the graph of $\bar H_j$. For fixed own-batch data each opposite restricted tuple is generic; hence
$$
       D_g'=C_j\cap A'_g,\qquad \dim D_g'=r_g .
$$
The only compatibility requirements on (4) and (5) are the comparisons on these $r_g$ common rows. For $\rho\in D_g'$ the comparison reads
$$
 g_{p_g}((\rho,\Theta_j^H\rho))
       +(\Theta_g\rho-\Theta_j^H\rho)(v)
   = \text{given scalar lift at }s_j
       +(\Lambda_g\rho)(z_*+Tz_D)
       +(\Theta_g\Lambda_g\rho)(z_D).                         \tag{6}
$$
Here the given scalar is the sum of the corresponding graph values on $s_j$ with their $\Lambda_g$ weights. This explicitly exhibits both free $D$ variables.

For generic data $D_g'\oplus\Lambda_g D_g'$ is direct. Indeed for fixed sum $A'_g$ the decomposition into ordered $f$-planes is generic. Equivalently in a diagonal basis for $\Lambda_g$, the intersection plane has general position. Since $2r_g\le t_gf$, one may pair $2r_g$ coordinates into $r_g$ disjoint pairs from different eigenvalue blocks whenever $t_g\ge2$: list coordinates round-robin by block and pair consecutive entries. The sums of the two basis vectors of each pair span a witness plane disjoint from its weighted image. For $t_g=1$ we have $r_g=0$ by $b_0\ge2d$. The condition does not depend on the common shift $-\mu_{p_g}$.

Conditional on the hats and the own-batch data, $\Theta_g$ is arbitrary generic by the affine-bundle dominance above. Thus its values on the two direct lists $\rho,\Lambda_g\rho$ are independently arbitrary. Consequently (6) has a generic joint coefficient matrix on $(v,z_D)$: from each row one freely positions both $D^*$ components, the other terms being fixed with respect to these lifts. Different opposing batches are independent. By (1) there are at most $2d$ rows, so **any** right side is attained. This is a nonempty open at fixed $j$ on the product incidence; intersect all finitely many such opens. No independence of witnesses for distinct labels is needed at this stage. Once in the common open, the choices in (2)–(5) use separate scalar columns, so all labels are realized together.

At each mark the full tangent annihilator restricts to $\bar H_i$ on the core. Its value on $F_0y_j$ is zero for labels of the same batch (distinct parameters and the own first arm), and its other values are forced by the pencil equations since $\lambda_i\ne\mu_{p_g}$. Equations (4) cut the core plane to precisely $\bar K_i$, and (2),(5) give exactly the prescribed graph lifts. Conversely those covectors pass both arms. This verifies the claimed generic full-tangent realization in (1), with no fictitious derivative rows.

## 2. Width-free numerical application

Assume a defect in the stated strips with $a=5$ or $6$. The archived upper and small-offset closures give
$$
          f\ge10,\qquad 3d\le b<(a-1)f,\qquad b\le(f-1)^2-a .
$$
Here $c/L>a/(1+\delta+1/b)-1$, so $c>E$; put $u=f/L,\ \alpha=1-L/c$. Use the necessary inequality
$$
                   ku<(1+u)(1/\alpha+u)                      \tag{7}
$$
of SHARED_SPINE §2. The ratio of the left to right sides increases in $u$ for fixed $\alpha$ in this range.

For $a=6$ take $(3,3,2,2)$ when $3b<10d$ and $(3,3,3,3)$ otherwise. In the first case $b_0\ge3f+2$, $r_3\le d-2$, $r_2\le2$ (subscripts here denote batch **sizes**), hence each sum in (1) is at most $2(d-2)+2$. In the second case $b_0\ge 3f+d/3$ and $r_3\le2d/3$. All other gates of (1) follow from $f\ge10$. We have $\alpha>.70$ since $b\ge42$. When $k=10$ we have $u\ge10/(140/3+4)$; when $k=12$ we have $u\ge10/54$. Substitution at these lower endpoints with $\alpha=.70$ contradicts (7) in both cases.

For $a=5$ take $(3,3,3)$, so $k=9$ and $b_0\ge3f\ge2d$. Here $r_g\le d$ and $2d\le3f$, proving (1). If $f\ge60$ then $b\ge189$ and $u\ge60/242$. For $u\ge.26$ we have $\alpha>.63$ by the bound on $c/L$. For $u\le.26$ instead use
$$
   \alpha>1-\frac{1+u+1/L}{5b/L-1-u-1/L}
       \ \ge\ 1-\frac{1.26+1/192}{5(189/192)-1.26-1/192}>.653 .
$$
The lower pairs $(u,\alpha)=(.26,.63),(60/242,.653)$ both contradict (7).

**C.** For $a=5$, $10\le f<60$, the exact loop in the accompanying replay uses precisely the $b$ bounds above and the complete critical interval $\lfloor L(R-1)/(E+1)\rfloor<c\le\lfloor LR/E\rfloor$. Of 3,847 triples, 120 require the sharper integer movement inequality (7) of SHARED_SPINE §3. All 8,243 candidate contact dimensions there are excluded. Only exact necessary scalar inequalities are used, not random rank tests or a claim about unbounded parameters by finite extrapolation. This finishes the strips.
