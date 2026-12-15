# Arbitrary batches of full actual tangent tests; no width cutoff for the upper endpoint when a ≥ 7

**M.** Write $d=E-b$ and $f=E-L=d-a+2$ (so $f$ is a scalar, not the layer polynomial). Suppose $f>0$, $2n+1\le a$, $n\ge2$. Take positive integers $t_1,\ldots,t_n$ and write $k=\sum_g t_g,\ b_0=b-k$. If
$$
 b_0\ge t_1 d,\qquad b_0\ge (t_g+2)d\quad(2\le g\le n),\qquad
 b_0\ge d+f\max_g t_g,                                      \tag{1}
$$
the first $k$ full projected pair tangents can be made a generic tuple of $L$-planes in dimension $E$ using genuine independent radial products defining the quotient. The precise assertion is dominance with a choice of basis of the quotient, for use in basis-invariant incidence tests. This strengthens the two-batch constructions FIVE_ROW and FULL_FIVE. In particular, **every strict long-third format with $a\ge7$ and $(E-b)/b\le19/250$ has full generic tangent rank, independently of its width**.

## 1. Positions of the prescribed dual planes

Use first space $A=\mathbb C^a$ and second space $Y$ of dimension $b$. We seek a surjection $A\otimes Y\to Y\oplus D$, $\dim D=d$, written as row maps $F_0,\ldots,F_{a-1}$, with $F_0$ the inclusion. Its kernel should have a basis of $r=ab-E$ rank-one products including $k$ designated tests. For each $g$ take private first-row indices $p_g=2g-1$ and $q_g=2g$. Choose a decomposition
$$
                Y=Y_0\oplus\bigoplus_{g=1}^n S_g,
              \qquad \dim S_g=t_g,\quad\dim Y_0=b_0 .
$$
Write $y_i$ for the basis vectors of $S_g$, indexed by that batch. Our desired dual planes $K_i\subset(Y\oplus D)^*$ have dimension $f$. Require those of batch $g$ to vanish on $S_g$, to restrict injectively to $Y_0\oplus D$ (restrictions $\bar K_i$), and allow arbitrary graph lifts to the other scalar spaces.

These choices dominate the full product of Grassmannians when the decomposition varies. Indeed for a generic tuple the common annihilator of the $g$-th list in $Y$ has dimension at least $b-t_g f\ge k$. Choose the $S_g$ successively in these annihilators, in direct sum. A general complementary $Y_0$ then gives injective restrictions even to $Y_0$ on each $K_i$, by $b_0\ge f$ and generic original restrictions to $Y$. The incidence parameter space of decompositions, restricted dual planes and free lifts is irreducible (Grassmannian bundles and vector bundles over the decomposition space). Thus further dense open conditions there preserve dominance.

## 2. Independent core gluing for arbitrarily many batches

On $Y_0$ first use the pre-glue target $Y_0\oplus\bigoplus_g D_g$ with $D_1=D$ and $\dim D_g=d$. In the $g$-th private pair of rows plus $e_0$ use only $Y_0\oplus D_g$, splitting the domain into $d$ blocks with lengths summing to $b_0$, each length at least $t_g$ for $g=1$, at least $t_g+1$ otherwise. As in FIVE_ROW §1, on each length-$h$ block set
$$
 F_0v_j=w_j,\quad F_{p_g}v_j=w_{j+1},\quad
 F_{q_g}v_j=\xi_j w_j+\eta_j w_{j+1} \quad(1\le j\le h),
$$
where consecutive $\xi$'s and consecutive $\eta$'s differ and $w_{h+1}$ is an extra coordinate in $D_g$. The $h$ products
$(e_{q_g}-\xi_j e_0-\eta_j e_{p_g})\otimes v_j$
and $h-1$ adjacent products
$(e_{q_g}-\xi_j e_0-\eta_{j+1}e_{p_g})\otimes(\rho v_j+\tau v_{j+1})$
with $\rho(\eta_j-\eta_{j+1})+\tau(\xi_{j+1}-\xi_j)=0$, $\rho\tau\ne0$, span the entire $2h-1$ dimensional kernel: eliminating row $q_g$ in the latter gives successive independent adjacent differences. The individual three-row kernels sum directly, since the private rows are disjoint and $F_0$ is injective. Their total dimension $n(2b_0-d)$ is the full kernel on the $2n+1$ rows, by surjectivity. Any additional first rows are zero on $Y_0$; include their coordinate products.

Fix distinct parameters $\lambda_i$ within each batch. In $Y_0\oplus D_g$ the pencil $F_{p_g}-\lambda_i F_0$ on $Y_0$ has annihilator an arbitrary-position $d$-plane after common changes in that batch: its restrictions to $Y_0$ sum directly for the $t_g$ labels by the block vectors $(1,\lambda_i,\ldots,\lambda_i^{h-1})$. For $g\ge2$ their sum $C_g$ is also disjoint from the last-coordinate row space $\operatorname{row}P_g$, where $F_{p_g}=(A_g,P_g)$ in that batch, by $h\ge t_g+1$. Postcomposing by automorphisms of $Y_0\oplus D_g$ preserving $Y_0$ and precomposing by the inverse on $Y_0$ preserves $F_0$; the common $\mathrm{GL}(Y_0)$ positions the restricted list arbitrarily subject to directness, and the shear $D_g\to Y_0$ assigns arbitrary graph lifts on this direct list. Different batches can use different such changes because their common row is unchanged.

Prescribe generic $d$-planes $\bar H_i\subset(Y_0\oplus D_1)^*$. Realize the first batch exactly and the others on restriction to $Y_0$. For every $g\ge2$ we may require
$$
       C_g,\quad\operatorname{row}P_1,\quad\operatorname{row}P_g
                      \text{ in direct sum}.                \tag{2}
$$
Indeed the two spaces from batch $g$ are already direct, $t_g d+2d\le b_0$, and an independent first-batch change makes each condition a nonempty open. These finitely many opens intersect in the irreducible product of change groups; their image is dense in the indicated prescription data. No simultaneous directness of all $C_g$ is needed.

For each $g\ge2$ fix an isomorphism $J_g:D_g\to D_1$. Quotient by the graphs $(G_gv,J_gv,v)$ in $Y_0\oplus D_1\oplus D_g$, with all other $D$ components zero. The resulting map to $Y_0\oplus D_1$ subtracts $\sum_{g\ge2}(G_gv_g,J_gv_g)$ from the first two components. It preserves the first batch, and on the $g$-th space it acts by the isomorphism $(y,v)\mapsto(y-G_gv,-J_gv)$. Thus matching that batch's prescribed lifts is exactly prescribing $G_g^*|_{C_g}$: a target covector $(\zeta,\theta)$ pulls back to $(\zeta,-G_g^*\zeta-J_g^*\theta)$, and the projected list is direct. These prescriptions are independent **for different $g$**.

For general $\lambda$ the map
$$
 y\longmapsto
 \left([(\lambda I+A_1+A_g)y]_{C_g^*},P_1y,P_gy\right)
            \quad\text{onto }C_g^*\oplus D_1\oplus D_g
$$
is surjective by the leading coefficient of a full minor using (2). For a basis $v$ of $D_g$, solve for $y\in Y_0$ with values the prescribed evaluation of $G_gv$ on $C_g$, and $J_gv,v$. Define $G_gv$ by the actual first component. The images of the genuine products $(\lambda e_0+e_{p_1}+e_{p_g})\otimes y$ span precisely this graph. Graphs are mutually independent by projection to $\bigoplus_{g\ge2}D_g$, so all $(n-1)d$ added products are independent modulo the previous kernel and account for the entire dimension difference. This gives the required radial basis for the core. In the glued core each designated pencil annihilator is exactly the prescribed $\bar H_i$.

## 3. Full arms at scalar labels

Take the $\bar H_i$ as general extensions of the $\bar K_i$; the flag incidence $\bar K_i\subset\bar H_i$ is irreducible and dominates both records separately. With hats denoting restrictions to $Y_0$, additionally require
$$
       \widehat H_j\oplus\bigoplus_{i\text{ in batch }g}\widehat K_i
           \quad\text{direct whenever }j\text{ is outside batch }g.    \tag{3}
$$
These are simultaneous nonempty open conditions by $d+t_g f\le b_0$. The lifts to the other scalar spaces in §1 remain free.

For $j$ in batch $h$ set $F_{p_h}y_j=\lambda_j y_j$, giving the marked radial $(e_{p_h}-\lambda_j e_0)\otimes y_j$. For each $l\in\{1,\dots,a-1\}\setminus\{p_h\}$ set
$$
 F_l y_j=\mu_{jl}y_j+(F_l-\mu_{jl}F_0)v_{jl},
                        \qquad v_{jl}\in Y_0.              \tag{4}
$$
This gives the additional radial $(e_l-\mu_{jl}e_0)\otimes(y_j-v_{jl})$. The $(a-1)k$ new products are independent modulo $A\otimes Y_0$ by their private nonzero-index projections at each scalar label. Since the quotient gains $k$ dimensions, this gives exactly the full radial kernel of dimension $r$.

For each $j$, choose a basis $g_{jl}$ of the annihilator of $\bar K_j$ in $\bar H_j^*$ indexed by the $a-2=d-f$ remaining indices $l$. Prescribe
$$
 \phi((F_l-\mu_{jl}F_0)v_{jl})=g_{jl}(\phi)
                       \quad(\phi\in\bar H_j).               \tag{5}
$$
If $l=p_g$ for some $g\ne h$, also prescribe
$$
              \bar\psi(v_{jl})=\psi(y_j)
                   \quad(\psi\in K_i,\ i\text{ in batch }g).             \tag{6}
$$
For each fixed $(j,l)$ there is **at most one** such $g$. Thus (3) makes the equations jointly soluble for general $\mu_{jl}$, by scaling (5) by $\mu_{jl}^{-1}$ and taking a leading minor. Avoid the finitely many $\lambda_i$. All these choices are independent.

A covector killing the full projected pair tangent at $i$ in batch $g$ must annihilate $(F_{p_g}-\lambda_i F_0)Y$ and every $F_l y_i$. It restricts to some $\phi\in\bar H_i$ and vanishes on $S_g$ by $F_0y_i=y_i$ and distinct parameters. On each other scalar $y_j$ it is forced by the pencil equation to take the value $\phi(v_{j,p_g})$, since $\phi F_{p_g}=\lambda_i\phi F_0$ on $Y_0$ and $\mu_{j,p_g}\ne\lambda_i$. The remaining first-arm conditions at $y_i$ are exactly $g_{il}(\phi)=0$. Thus $\phi\in\bar K_i$, with all lifts correct by (6); conversely every prescribed covector passes all tests. This proves the stated dominance for full tangents. The specialization only transfers basis-invariant closed incidence on the open of independent radial products and correct marked tangent dimensions, not genericity of ancillary contact data at the special radial list.

## 4. Application with no width cutoff for $a\ge7$

Assume a strict long-third defect with $a\ge7$ and $\delta=d/b\le19/250$. Archived $f\le9$ and AXIS_SUM imply
$$
             f\ge10,\qquad b\le(f-1)^2-a .                   \tag{7}
$$
Here $E\ge L$ directly from strictness. Since $b\ge250d/19>13(f+5)$, (7) forces $f^2-15f-71>0$, hence $f\ge19$ and $b\ge316$. From $E=\lfloor abL/(L+c)\rfloor$,
$$
        c/L> a/(1+\delta+1/b)-1,\qquad c>E,\qquad
        \alpha=1-L/c>
        \begin{cases}.817 & a=7,\\ .84 & a\ge8.\end{cases}              \tag{8}
$$
In particular every possible support $p\le E$ satisfies $p<c$. Use the genuine movement inequality of EFFECTIVE_OUTER §1 with $H=E-p$, contact dimension $m\ge1$, $L-w=m+j$, $s=p-w$, $x=1-w/c\in[\alpha,1]$, and $u=f/L$:
$$
             H/m<1+u/x,\qquad s>u\alpha w/x .
$$
The second follows from $s\ge uL-(H-m)$ and $m\le L-w$. By §§1–3 the incidence with any $H$-plane meeting each of $k$ full projected pair tangents in dimension at least $m+j$ requires $k(m+j)s\le pH$: for each general $L$-plane the incidence at fixed $H$-plane has codimension $(m+j)(E-H-L+m+j)=(m+j)s$, and projecting over the Grassmannian is proper. As $p=w+s$, we get
$$
          ku\alpha < (x+u\alpha)(1+u/x)\le(1+u\alpha)(1+u).             \tag{9}
$$
The last expression bounds both endpoint values of the convex function since $0<u\le\delta<1$.

Set $n=\lfloor(a-1)/2\rfloor$ and
$$
       t=\left\lfloor\frac{b-2d-1}{d+n}\right\rfloor,
       \qquad t_1=t+1,\qquad t_g=t\ (g\ge2),\qquad k=nt+1 .
$$
Then $t\ge1$ since $n/b\le\delta/2$, and $b_0=b-nt-1\ge(t+2)d$ ensures all of (1). The floor gives $k\ge n(b-3d-n)/(d+n)$, since the omitted term is $1-n/(d+n)>0$. Thus
$$
    ku\ \ge\ \frac{nf}{f+a-2+n}\,
          \frac{1-3\delta-n/b}{1+(a-2)/b}
         \ \ge\ \frac{nf}{f+a-2+n}\frac{.734}{1.076}.
$$
For $a=7$ the first factor is at least $57/27$, and for $a\ge8$ it is at least $57/28$ by $a-2\le2n$, $n\ge3$, $f\ge19$. In the former case $(57/27)(.734/1.076)>1.076(1/.817+.076)$; in the latter $(57/28)(.734/1.076)>1.076(1/.84+.076)$. All displayed decimals are exact rationals. Both contradict (9). No tuple remains at these dimensions. The conclusion concerns the actual full tangent map, so its nonzero full minor specializes to the stipulated integer grid by the usual degree interpolation.
