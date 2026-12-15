# Two batches of arbitrary **full projected pair tangents**

**M.** Let $a\ge5$, $d=E-b>a-2$, $d_*=E-L=d-a+2$. Take positive integers $t_1,t_2$ and put $b_0=b-t_1-t_2$. Suppose
$$
  b_0\ge t_1d,\qquad b_0\ge(t_2+2)d,\qquad
  b_0\ge \max(t_1,t_2)d_*+d .                                   \tag{1}
$$
In testing a closed, basis-invariant incidence property one may replace the first $t_1+t_2$ **full** projected pair tangents by arbitrary generic $L$-planes in dimension $E$, not just the pure second arms of dimension $b-1$. More precisely, a dense set of such tuples is realized using a basis of genuine radial products for the quotient kernel, containing the indicated test products, at which all test tangents have the correct dimension. This is an independent strengthening of FIVE_ROW.md §§1–2. Its application in §4 proves an explicit low-ratio theorem already at $b\ge100a^2$.

## 1. Reserving the scalar labels

Write the second space as $Y=Y_0\oplus S_1\oplus S_2$, with dimensions $b_0,t_1,t_2$ respectively, and the target quotient as $Y\oplus D$, $\dim D=d$. Fix a basis $y_i$ of each $S_g$, indexed by its test labels. Row $e_0$ implements the natural inclusion $F_0:Y\hookrightarrow Y\oplus D$. The two principal rows are $e_1,e_3$ for batches 1 and 2, with companions $e_2,e_4$.

Our desired tangent annihilators $K_i$ are $d_*$-planes in $(Y\oplus D)^*$. For $i$ in batch $g$, require $K_i$ to vanish identically on $S_g$, and to restrict injectively to $Y_0\oplus D$. Denote the restricted plane by $\overline K_i$. For a fixed decomposition we take arbitrary generic $\overline K_i$ and arbitrary graph lifts to the opposite scalar space. **When the decomposition varies these data dominate the full product of Grassmannians.** Indeed for any generic list of $K_i$, the common annihilator in $Y$ of the batch-$g$ list has dimension at least $b-t_g d_*\ge t_1+t_2$ by (1). Choose $S_1,S_2$ of the prescribed dimensions in these annihilators, disjoint by choosing them in order. A general $b_0$-plane in $Y$ is both complementary to their sum and has the required injective restrictions on all $K_i$, since $b_0\ge d_*$ and the original restrictions to $Y$ are injective. This proves dominance. Equivalently, the parameter space with the indicated decompositions, restricted planes and arbitrary graph lifts is irreducible, so additional dense open requirements in it are legitimate.

## 2. The rectangular cores

On $Y_0$ alone use the construction of FIVE_ROW.md without the scalar blocks. For each batch use $d$ rectangular blocks of total domain length $b_0$ with individual lengths at least $t_1$ in the first batch, at least $t_2+1$ in the second. At prescribed distinct parameters $\lambda_i$ in a batch, the principal pencil $F_{p_g}-\lambda_i F_0$, $p_1=1,p_2=3$, is injective on $Y_0$ with annihilator $\overline H_i$ of dimension $d$ in $(Y_0\oplus D)^*$. These lists can be prescribed generically and jointly. Indeed their restrictions to $Y_0$ are direct within each batch by Vandermonde, and for the second batch also avoid its last-coordinate row space. Apply the same companion radials and gluing as in FIVE_ROW.md: the graph-lift requirement now uses $t_2d+2d\le b_0$, precisely (1). The kernel on $\mathbb C^a\otimes Y_0$ has a radial basis, with extra first rows if any acting as zero there. No scalar test product is required in this intermediate construction.

Enlarge each $\overline K_i$ to a $d$-plane $\overline H_i$ and use these as the pencil annihilators. This is allowed with generic data by the incidence of pairs $\overline K_i\subset\overline H_i$: it is irreducible and projects onto either Grassmannian, so a dense set of realizable $\overline H_i$ with general subplanes still gives a dense set of the desired $\overline K_i$. Use the following further open requirements, writing hats for restrictions to $Y_0$:
$$
    \{\widehat K_i:i\text{ in batch }g\}
       \ \text{together with }\widehat H_j
       \ \text{are in direct sum for each }j\text{ outside batch }g .
                                                               \tag{2}
$$
These follow for generic such data from $t_gd_*+d\le b_0$. All graph lifts of the $\overline K_i$ to the opposite scalar space remain free.

## 3. Extending to the scalar labels by genuine radial products

The genuine marked product at $j$ in batch $g$ will be
$$
                 (e_{p_g}-\lambda_j e_0)\otimes y_j .
$$
Set $F_{p_g}y_j=\lambda_j y_j$. At all other nonzero row indices $l\ne p_g$ (that is, $1\le l<a$ except $p_g$), set
$$
         F_l y_j=\mu_{jl}y_j+(F_l-\mu_{jl} F_0)v_{jl},
                     \qquad v_{jl}\in Y_0,                   \tag{3}
$$
where the action on $Y_0$ is already fixed. For every such choice the product
$(e_l-\mu_{jl}e_0)\otimes(y_j-v_{jl})$ belongs to the kernel. These and the marked products add exactly $(a-1)(t_1+t_2)$ independent radials modulo $\mathbb C^a\otimes Y_0$, by projection to the scalar labels. Since the map is still onto, this is precisely the extra kernel dimension, giving $ab-E=r$ independent radial marks altogether.

At each $j$ fix a basis of the annihilator of $\overline K_j$ inside $\overline H_j^*$ indexed by the $a-2$ choices of $l$ in (3), and call it $g_{jl}$. Prescribe
$$
       \phi((F_l-\mu_{jl}F_0)v_{jl})=g_{jl}(\phi)
                      \quad(\phi\in\overline H_j).            \tag{4}
$$
When $l$ is not the opposite principal row, this is possible for general $\mu_{jl}$, since the leading coefficient of the map on covectors is the injective restriction to $Y_0$. When $l=p_{g'}$ is the opposite principal row, impose additionally
$$
        \overline\psi(v_{jl})=\psi(y_j)
               \quad(\psi\in K_i,\ i\text{ in batch }g').   \tag{5}
$$
Here $\overline\psi$ denotes restriction to $Y_0\oplus D$. Equations (4)–(5) are jointly solvable for general $\mu_{jl}$ by (2), taking the leading coefficient of a full minor after scaling the rows of (4) by $\mu_{jl}^{-1}$. Avoid the finitely many pencil parameters. The choices are independent for each $j,l$ because the scalar labels are a common basis complement and the actions on $Y_0$ are fixed.

We check both arms at test $i$ of batch $g$. The covector must kill $(F_{p_g}-\lambda_iF_0)Y$ and every $F_l y_i$ including $l=0$. Its restriction $\phi$ to $Y_0\oplus D$ belongs to $\overline H_i$. It vanishes on all of $S_g$, since it kills $y_i$ and the other principal scalars have distinct parameters. For a label $j$ in the other batch, its value on $y_j$ is forced to be $\phi(v_{j,p_g})$: on $Y_0$ we have $\phi F_{p_g}=\lambda_i\phi F_0$, so the pencil equation at $y_j$ reduces to this equality times the nonzero $\mu_{j,p_g}-\lambda_i$. Finally the remaining first-arm tests at $y_i$ are exactly $g_{il}(\phi)=0$ by (3)–(4). Hence $\phi\in\overline K_i$, and (5) ensures the forced opposite scalar lifts are exactly the prescribed ones. Conversely every prescribed covector passes all tests. Thus the full true tangent annihilator is precisely $K_i$, of dimension $d_*$, as asserted.

## 4. Finite consequence and an explicit lower endpoint

In any proper-support defect $p<c$ use the genuine notation $H=E-p$, $m,j,w$, $s_P=p-w$, $u=E/L-1>0$, $\alpha=1-L/c>0$, $x=1-w/c$. Then $\alpha\le x\le1$ and
$$
       H/m<1+u/x,\qquad s_P>u\alpha w/x .                     \tag{6}
$$
Indeed the movement argument of EFFECTIVE_OUTER.md §1 gave $(c-w)(H-m)<cum$; use $s_P\ge uL-(H-m)$ and $m\le L-w$ without weakening the denominator. Testing $k=t_1+t_2$ generic full $L$-planes now gives
$$
             k(m+j)s_P\le pH ,
$$
by the identical Schubert dimension count of GRAPH_QUOTIENTS.md with $L$ replacing $b-1$ and $\dim(S\cap T_i)=L-w=m+j$. The use of specialization is valid because all the projected test tangents have the correct rank, and incidence with a candidate $H$-plane is closed by projectivity. Thus
$$
 k u\alpha <(x+u\alpha)(1+u/x)
         \le (1+u\alpha)(1+u)\qquad (0<u\le1).                \tag{7}
$$
For the last inequality the function of $x$ is convex, and its value at $1$ minus its value at $\alpha$ equals $(1-\alpha)(1-u^2)\ge0$.

In particular H3 holds whenever
$$
         a\ge5,\quad c>L,\quad b\ge100a^2,\quad
                         0\le (E-b)/b\le19/250.               \tag{8}
$$
Suppose otherwise, put $\delta=d/b$, and use AXIS_SUM.md and the archived $E-L\le9$ cases to take $d>\sqrt b$. Since $b\ge2500$,
$$
   c/L\ge a/(1+\delta+1/b)-1,\qquad
              \alpha>.725,\qquad c>E ,
$$
so (6) applies. Set $t=\lfloor(b-2d-1)/(d+2)\rfloor$, $t_1=t+1,t_2=t$. Then $b_0=b-2t-1\ge(t+2)d$, implying (1), and $t\ge1$. Since $k=2t+1\ge(2b-5d-4)/(d+2)$, we have
$$
     ku\ge (2-5\delta-.0016)
                  (1-a/d)/1.002 .
$$
For $\delta\le.02$, use $a/d<.1$ in this bound to get $ku>(1+\delta)(1/.725+\delta)$. For $.02\le\delta\le.076$, use $a/d\le .002/\delta$. The expression
$$
 (2-5\delta-.0016)(1-.002/\delta)/1.002
                       -(1+\delta)(1/.725+\delta)
$$
is concave and is positive at both endpoints (greater than $.27$ and $.006$ respectively, by rational arithmetic). This contradicts (7) since $u\le\delta$.

No finite rank experiments or unspecified asymptotic cutoffs are needed here. The critical full minor gives the official integer-grid witness by the usual interpolation. The hypotheses (1) are sufficient, not claimed optimal.
