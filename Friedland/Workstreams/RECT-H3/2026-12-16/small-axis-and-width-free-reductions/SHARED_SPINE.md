# Shared projection and eigenvector radials: wider unrestricted strips

**M.** In the strict long-third problem set
$$
 n=a-2,\quad f=E-L,\quad d=E-b=f+n,\quad \delta=d/b.
$$
Then the actual generic critical tangent rank is $abc$, hence the official bounded integer-grid witness exists, throughout
$$
 \boxed{a\ge7,\quad \delta\le1/3}
 \qquad\text{or}\qquad
 \boxed{a\ge11,\quad \delta\le1/2}.                            \tag{A}
$$
There is no asymptotic qualifier. The only finite checks below are elementary scalar inequalities (exact replay supplied), not random linear algebra. We use the true contact motion from EFFECTIVE_OUTER §1, the archived $f\le9$ closure and AXIS_SUM. The notation and scalar-label extension in §§1,3 of FULL_MULTIBATCH are reused.

## 1. One extra first row per batch after the first

Suppose $f>0$. Take up to $n=a-2$ nonempty batches, with sizes $t_g$, sum $k$, and $b_0=b-k$. It suffices that
$$
              b_0\ge d\max_g t_g,\qquad
              b_0\ge d+f\max_g t_g .                         \tag{1}
$$
Under (1) a generic tuple of $k$ full projected pair tangents of dimension $L$ can be realized up to a choice of quotient coordinates by an actual independent radial basis with the designated marks, in the sense of dominance in FULL_MULTIBATCH. In particular, no generic-position assumption on unknown contact spaces is made.

Use the scalar reserves and prescribed $K_i\subset(Y\oplus D)^*$ as in FULL_MULTIBATCH §1. The inequalities there only need $b-t_gf\ge k$ and $b_0\ge f$. It remains to realize on the domain $Y_0$ the desired generic extended core planes $\bar H_i\subset(Y_0\oplus D)^*$ of dimension $d$, with direct restrictions within each batch. Row $0$ remains the inclusion. For the first batch use rows $1,2$ with the rectangular companion construction of FULL_MULTIBATCH §2, each of the $d$ block lengths at least $t_1$. It is surjective onto $Y_0\oplus D$, has a radial kernel basis, and realizes a generic first list by the stated Vandermonde and shear argument. Write
$$
                    F_1=(A_1,P),\quad P:Y_0\longrightarrow D
                         \ \text{surjective}.
$$

For each additional batch $g$ use **just one** new row $p_g=g+1$, and set
$$
                         F_{p_g}=(A_g,P)
$$
with the **same** $P$ and independent variable $A_g\in\operatorname{End}(Y_0)$. Put $p_1=1$. For each additional row require $A_g-A_1$ to have distinct eigenvalues, a nonempty open over every fixed first construction. An eigenbasis $v_j$, $(A_g-A_1)v_j=\mu_jv_j$, supplies the $b_0$ genuine products
$$
             (e_{p_g}-e_1-\mu_j e_0)\otimes v_j .
$$
They are independent modulo the earlier rows by projection onto the new row, and account for the entire kernel increment. Unused first rows can be zero on the core with their coordinate products. Thus no auxiliary gluing dimensions or independent extra companions are needed.

We prove that each new batch gives a generic list of $\bar H_i$ **even for fixed $P$**. Use distinct fixed $\lambda_i$ in the batch. On the nonempty open product where restrictions of the $d$-planes to $Y_0$ are jointly direct, impose for every $(\zeta,\theta)\in\bar H_i$
$$
              \zeta A_g=\lambda_i\zeta-\theta P.               \tag{2}
$$
These equations are jointly soluble by directness; the incidence is an affine bundle of dimension $b_0(b_0-t_gd)$ in each fibre, hence irreducible. The open where all $F_{p_g}-\lambda_i F_0$ have full domain rank is nonempty: use the rectangular shifts of lengths at least $t_g$, followed by a change of domain and matching change of $Y_0$ in the target to realize the given surjection $P$ (any two onto maps to the fixed $D$ are related by a change of domain). The pencil annihilators then have direct restrictions by Vandermonde. Therefore that open projects densely to the tuples. On it the equations (2) prescribe the actual annihilators, not merely subplanes. Equivalently the resulting rational map from the corresponding open in $\operatorname{End}(Y_0)$ dominates the desired product. The further simple-spectrum condition preserves this dominance. The different new rows are independent over the first construction, so the **joint** list is dense too: every general first record allows dense choices in all other coordinates. This argument does not assert that all core matrices are independent of $P$.

Now extend the desired $\bar K_i$ to these generic $\bar H_i$ by the flag incidence and use FULL_MULTIBATCH §3 unchanged, with the present private principal indices: each scalar extension equation pair is imposed only on one own $\bar H_j$ and at most one other batch of restricted $\bar K_i$. The direct-sum requirements (3) there follow from $d+t_gf\le b_0$. Only the core, not the scalar extension, uses a common $P$. Exactly $a-2$ nonzero-index rows remain at each marked product after omitting its principal row, precisely the dimension needed to cut $\bar H_j$ to $\bar K_j$. This yields the claimed full tangent test.

## 2. A scalar consequence with optimized integer counts

Suppose a generic defect in (A). By the archived closures we need only consider
$$
    f\ge10,\qquad b\le(f-1)^2-a .
$$
Write $\alpha=1-L/c$. From $c/L>a/(1+\delta+1/b)-1$ we have $c>E$ and
$$
 \alpha>\alpha_0=\begin{cases}
 .759 &\text{if }a\ge7,\ b\ge3d,\\
 .838 &\text{if }a\ge11,\ b\ge2d .
 \end{cases}                                                 \tag{3}
$$
Use either applicable row; the lower bounds on $b$ are at least $45$ and $38$ respectively. In particular $p<c$. Set $u=f/L$. The actual contact movement and the Schubert bound of FULL_MULTIBATCH §4 with the new $k$ imply
$$
                 ku<(1+u)(1/\alpha+u).                       \tag{4}
$$

Define
$$
 t=\min\left(\left\lfloor\frac b{d+n}\right\rfloor,
               \left\lfloor\frac b d\right\rfloor-1\right)\ge1,\qquad
 k=\max\{nt,\ b-\max((t+1)d,d+(t+1)f)\}.                     \tag{5}
$$
The uniform $t$ labels per batch meet (1) since $d=f+n$. If the second count is larger, it is strictly below $n(t+1)$ by maximality of $t$, and is realized by increasing that many of the $n$ batch sizes from $t$ to $t+1$, again meeting (1).

For fixed $n,f,t$, put
$$
 C=\max((t+1)(f+2n),(t+2)(f+n)),\qquad u_t=f/C .
$$
Then $k=\max(nt,b+n-C+nt)$. A necessary inequality is
$$
           nt u_t<(1+u_t)(1/\alpha_0+u_t).                    \tag{6}
$$
Indeed if $L=b+n\le C$, use $k=nt$ and $u\ge u_t$ in (4), noting that $u/((1+u)(1/\alpha_0+u))$ increases for $0<u\le1/2$. If $L\ge C$, then $ku=f[1-(C-nt)/L]\ge ntu_t$ and $u\le u_t$. This proves (6).

The left/right ratio in (6) increases separately in $t,n,f$ (at fixed $\alpha_0$). For $t$ or $n$ increasing, $ntu_t$ is nondecreasing while $u_t$ decreases, by both expressions for $C$. For $f$ increasing, $u_t$ increases and the preceding monotone function applies. The following exact rational corners strictly contradict (6), so they also exclude all coordinatewise larger cases at their respective $\alpha_0$:
$$
\begin{array}{c|rrr|c}
 \alpha_0&n&f&t&u_t\\\hline
 .759&5&12&2&12/68\\
 .759&6&10&2&10/66\\
 .838&9&11&1&11/60\\
 .838&10&10&1&10/60
\end{array}
$$
For the first row of (3), $n\le8$ implies $f\ge n$ and $b\ge3d\ge2(d+n)$, so $t\ge2$. Cases $n\ge9$ use the second row of (3) instead. Thus only $(a,f)=(7,10),(7,11)$ in the first strip and $(11,10)$ in the second remain.

## 3. Exact integer closure of the three corners

Here is a small exact-arithmetic check with all loop bounds and the additional inequality made explicit. The cap $b\le(f-1)^2-a$ and the exact ceiling condition give
$$
 b\in[3d,(f-1)^2-a]\quad(a=7),\qquad
 b\in[2d,(f-1)^2-a]\quad(a=11),\qquad
 \left\lfloor\frac{L(r-1)}{E+1}\right\rfloor<c\le
                    \left\lfloor\frac{Lr}E\right\rfloor .
$$
Among the resulting $142,223,226$ triples respectively, (4) alone leaves just $(a,b,c)=(7,54,260\ldots264),(7,55,266\ldots270),(11,48,386\ldots392)$. These are only scalar survivors of (4), not actual defects.

For the remaining check put $X=H-m\ge0$. Since $w=L-m-j\ge1$, the exact proper-support movement inequality gives
$$
  0\le X\le X_m=
    \left\lfloor\frac{(r-c)m-\sigma-1}{c-L+m}\right\rfloor
    <f,\qquad 1\le m<L .
$$
Indeed $(r-c)m-\sigma\le c f m/L$ and $cm<L(c-L+m)$. Furthermore $s=f-X+j$ and $p=E-m-X$. Thus the Schubert condition $k(m+j)s\le pH$ requires
$$
               km(f-X_m)\le(E-m-X_m)(m+X_m).                  \tag{7}
$$
This follows by dropping $j$ and increasing $X$ to $X_m$: $(f-X)/[(E-m-X)(m+X)]$ is decreasing because $E-m>f$. The direct loop over the $977$ candidate $m$ values leaves none. This proves (A). All finite operations in the replay compare necessary integer inequalities, with no use of sampled geometric ranks.
