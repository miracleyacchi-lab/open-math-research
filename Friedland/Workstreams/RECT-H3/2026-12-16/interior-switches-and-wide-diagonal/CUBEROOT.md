# The missing q=1 normalized polynomial-bin rank by a cubic-root degeneration

**M (original normalized tests).** Work over $\mathbf C$. Take $M$ labels, $1\le p\le M$ of them selected, $K,\ell\ge1$, $0\le d\le M-1$, and the original local model of G49A/G50A/G52B. For a generic $d$-plane $W$ in the ones kernel, generic projected columns $Y_i\in\mathbf C^K$, slopes $t_i$ distinct and nonzero, generic scalars $v_i$ and generic $z_i\in\mathbf C^\ell$, use the following tests at every selected $i$:
$$
Y_i\otimes z_i,\quad
\Big(\sum_{j=1}^M w_j\,\frac{v_j-v_i}{t_j-t_i}Y_j\Big)\otimes z_i,\qquad w\in W.
$$
As usual choose the diagonal freely by adding an ordinary row. If $M\ge K+3$, the rank is
$\min\{p\min(d+1,K),K\ell\}.$
The new part is $\ell<p<2\ell$ (or that range after discarding excess selected labels). No augmented diagnostic is asserted. This is a local result, not by itself a global H3 construction.

**Dependencies.** In Friedland/Workstreams/RECT-H3/2026-12-15 at d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69 see singleton-polynomial-bins-and-divisible-closure/PROOF.md §1 (G49A, including coefficient extraction and genuine normalization) and multi-overlap-token-flags-and-odd-cycle-repair/PROOF.md §§0,2 (G52B and its prior gates). The two degenerations and the shift implementation below are new arguments, not assumptions on independent test directions.

## 1. Reduction and notation

The cases $d=0$, $n=d+1\ge K$ or $p\le\ell$ are the easy cases of the cited local results. Indeed, for each fixed $i$ independently the derivative coefficient rows together with the ordinary coordinate have rank $d+1$ before projection by generic $Y$, as one may use $v_j=t_j$ and $W$ lies in the ones kernel. These per-label rank opens intersect. Independent third columns then suffice if $p\le\ell$; if $d+1\ge K$, every factor space on the middle side is filled at each label, and for $d=0$ ordinary decomposable rows generically reach the lesser of their number and the ambient dimension. For $n<K$ put $p'=\min(p,\lceil K\ell/n\rceil)$. If $p'\ge2\ell$ use G52B. Otherwise $p'>\ell$; it is enough to attain the rank with $p'$ selected labels, as discarding any excess loses no required rank. Rename $p'$ as $p$. Set
$$
p=\ell+v,\quad 0<v<\ell,\qquad \ell=kv+w,\quad 0\le w<v,\quad k\ge1.
$$
Here $v$ is an integer, not a label perturbation $v_i$. We may replace $K$ by $\min(K,n+\lceil nv/\ell\rceil)$: if the latter is smaller, embedding the smaller middle space back into the larger preserves the needed full **row** rank. Still write $K$ for this working dimension, and put $s=K-n$. Then
$$
1\le s\le\lceil nv/\ell\rceil.
$$

Choose run lengths by
$$
r_j=\lfloor j\ell/v\rfloor-\lfloor(j-1)\ell/v\rfloor\quad(1\le j<s),\qquad
r_s=d-\lfloor(s-1)\ell/v\rfloor.
$$
Each prior run has length $k$ or $k+1$. Because $(s-1)\ell/v<n=d+1$, the final length is nonnegative. Its zero case is treated separately. The desired **nullity** in the working space equals
$$
[K\ell-np]_+=[s\ell-nv]_+.
$$

## 2. The limiting row recurrence

Choose a $p$-space, an invertible diagonalizable operator $D$, and a commuting operator $T$ with $T^3=I$. Also choose a surjective $v$-row matrix $N$ and write $U=\ker N$ of dimension $\ell$. Use simultaneous eigenbasis coordinates of $D,T$, with eigenvalues $D_i,\tau_i^{-1}$ respectively. Choose the selected third columns so that the $p$ by $\ell$ matrix with rows $z_i^\mathsf T$ is an isomorphism onto $U$. Thus in a test for the right kernel each middle coefficient column has an independent unknown $X\in U$, its values at the $p$ selected labels. Use slopes
$$
 t_i=\tau_i-\epsilon/(3D_i)+O(\epsilon^2),\quad \tau_i^3=1,\qquad v_i=t_i^4-t_i.
$$
Choose higher terms to make slopes distinct for small generic nonzero $\epsilon$ even in repeated eigenspaces. Complete the unselected slopes distinctly and use the same polynomial, with diagonal derivative $4t_i^3-1$.

Recall the G49A basis: for $H_0=\prod_{i=1}^M (x-t_i)$ let $P_j$ be the polynomial part of $H_0/x^{M-j}$, $0\le j<M$. Write $Y_i=\sum_j c_j P_j(t_i)$ with middle vectors $c_j$. For each marker $a\ge3$ take the functional extracting the $P_a$ coefficient of degree-$<M$ interpolation. The $d$ distinct markers give independent vectors in the ones kernel and span the chosen $W$. The completed derivative middle vector at label $i$ for marker $a$ is exactly
$$
(t_i^3-1)c_a+t_i^2 c_{a-1}+t_i c_{a-2}+c_{a-3}.
$$
Indeed multiplication of $P_j$ by $x$ advances its index modulo $H_0$ up to a constant, so the extraction against $x^l P_j$ for $l\le3\le a$ gives $1_{j+l=a}$. This holds before the degeneration: no independent rows are invented.

Assume first $r_s>0$. Allocate one seed middle coordinate $X_0$, $d$ successive marker coordinates $X_1,\ldots,X_d$, a new reset coordinate for the start of each run except the first, and one ordinary extra coordinate. This totals $1+d+(s-1)+1=K$. In exponent positions 0 and 1 put the ordinary polynomial
$$
 e_{X_d}+x e_{\rm extra}
$$
expressed in $P_0,P_1$; $e$ denotes the corresponding middle unit vector. Leave positions 2 and 3 zero. At position 4 put $\epsilon^{d+1} e_{X_0}$. For marker $j=1,\ldots,d$ put $\epsilon^{d+1-j} e_{X_j}$ at the next position, inserting immediately **before** it a reset coefficient $\epsilon^{d+2-j} e_{\rm reset}$ exactly when starting another run. Unused positions are zero. The total position count is $4+1+d+(s-1)=K+3$, within budget.

Divide marker $j$ at label $i$ by $\epsilon^{d+2-j}\tau_i^2$. Since $(t_i^3-1)/(\epsilon\tau_i^2)\to-1/D_i$, only the preceding endpoint, and a reset if present, survive alongside the new endpoint. The first marker cannot see ordinary coefficients. In the limit the kernel equations are
$$
 X_j=D X_{j-1}\quad\hbox{without reset},\qquad
 X_j=D(X_{\rm reset}+T X_{j-1})\quad\hbox{at reset}.
$$
The ordinary equation is $X_{\rm extra}=-T X_d$, equivalent to $NT X_d=0$ with the extra variable determined. All coordinate unknowns lie in $U$. Scaling was legal at nonzero parameters; a limiting rank lower bound transfers back by minors.

Consequently introduce a state $Z_j$ for each **run**, the first being $X_0$ and later ones $X_{\rm reset}+T X_{\rm prior\ endpoint}$. The entire kernel is in bijection with
$$
NZ_1=0,\qquad ND^i Z_j=0\ (1\le i\le r_j),\qquad
NZ_{j+1}=NT D^{r_j} Z_j,\qquad NT D^{r_s}Z_s=0. \tag{1}
$$
The linking equation is for $1\le j<s$. Endpoints within a run are $D^i Z_j$; resetting recovers $X_{\rm reset}$ uniquely, since equality after applying $N$ is exactly the condition that its difference lie in $U$.

If $r_s=0$, use only the first $s-1$ runs (so $s\ge2$), with their usual links but **no** terminal condition. The last two independent middle variables are assigned entirely to the ordinary polynomial $e_1+x e_2$ instead of duplicating an endpoint. This saves one position. The ordinary system has row rank $p$ provided $NT|_U$ is onto, verified below.

## 3. Realizing the modular shift with genuine order-three operators

Let $V=\mathbf C^v$ in its coordinate order and $J:\mathbf C^w\hookrightarrow V$ the inclusion into the last $w$ slots. Model the $p$-space as $k+1$ copies of $V$ and one copy of $\mathbf C^w$, so
$$
 D=\operatorname{diag}(\lambda_1 I,\ldots,\lambda_{k+1} I,\lambda_* I),
 \qquad N(x)=\sum_{i=1}^{k+1}x_i+Jx_*,
$$
with distinct nonzero scalars. The last summand is omitted when $w=0$.

Suppose first $w>0$. Write $\pi(l)=l+w\bmod v$ (residues $1,\ldots,v$). Color its directed edges with two colors so no three consecutive edges have the same color in any cycle: alternate, allowing the two same-colored edges at the join in an odd cycle. There are no loops. Let $B_i$ for $i=1,2$ send $e_l$ to $e_{\pi(l)}$ on edges of color $i$, and to zero on the rest. Each colored subgraph consists of disjoint paths of at most two edges and isolated vertices. Choose diagonal matrices $\Delta_i$ with cube-root-of-unity entries distinct along each path. Then
$$
 T_i(\eta)=\Delta_i+\eta^{-1} B_i
$$
is diagonalizable with cube equal to the identity on each path, by triangularity and distinct diagonal entries. Use $T(\eta)$ given by these matrices in the first two $V$ blocks, identity elsewhere. This commutes with $D$ and is admissible in §2 for each $\eta\ne0$.

In (1) replace $Z_j$ by $\eta^{1-j}\widetilde Z_j$ and clear factors. The transition and final right-hand operators $NT$ become $\eta NT$. At the limit they become the single operator
$$
 C(x)=B_1 x_1+B_2 x_2.
$$
The same rescaling applies to a prefix without terminal condition; for the independent ordinary system test surjectivity of $\eta NT|_U$ at the limit. We may work in these block coordinates, since for each $\eta\ne0$ the earlier simultaneous diagonalization changes the kernel problem by isomorphisms. The new limiting rank is again a lower bound, not an assumption of independently chosen operators. When $w=0$ use a nontrivial scalar cube root on the first block and identity on the others, with no $\eta$ scaling. On any state satisfying $ND^r Z=0$, including $r=0$ when $NZ=0$, $NTD^r Z$ then equals $(\omega-1)\lambda_1^r x_1$. We write $C D^r$ for this output on such states too.

### Transition rules

For a run of length $r$ write its input $h=NZ$, output $h'=C D^r Z$, and impose $ND^i Z=0$ for $1\le i\le r$. The following rules follow by Vandermonde interpolation.

* $r=k$. For given $h$, there is one free vector $y=x_*\in\mathbf C^w$. For $i\le k+1$,
$$
 x_i=\nu_i h-\mu_i J y,
$$
where $\nu_i,\mu_i$ are the Lagrange weights at $0,\lambda_*$ on the $k+1$ nodes $\lambda_i$. All weights are nonzero. Thus when $w>0$ the map from the first $v-w$ entries of $h$ (remaining entries zero) to $h'$ at $y=0$ is the shift by $w$ onto the last $v-w$ entries, with nonzero scalar weights. The map from $y$ to $h'$ is the shift of the last $w$ slots onto the first $w$ with nonzero weights. Indeed each coordinate contributes through exactly one of $B_1,B_2$, multiplied by its corresponding nonzero weight times $\lambda_i^k$. When $w=0$ there is no free vector and the output is an invertible scalar times $h$.

* $r=k+1$. The first $v-w$ input coordinates must vanish: there are only $k+1$ nodes there, all nonzero, and moments $1,\ldots,k+1$ vanish. On the last $w$ entries the input determines all coordinates by the $k+2$ Lagrange weights at zero using also $\lambda_*$. The output is therefore a nonzero weighted shift of these last $w$ entries onto the first $w$. This also covers $w=0$ (only zero allowed).

* $r\ge k+2$. All states must vanish by the nonzero-node Vandermonde test.

* $0\le r<k$. The map from $Z$ to $(NZ,NDZ,\ldots,ND^r Z)$ is onto by the first $r+1$ nodes. On its kernel the output $C D^r$ is onto $V$: support $Z$ on just the first $r+2$ nodes and take their scalar kernel vector for moments $0,\ldots,r$, multiplied by an arbitrary vector of $V$. Every coefficient is nonzero by the Vandermonde minors. For $w>0$ the output is a weighted permutation as the first two coefficients are nonzero; for $w=0$ it is a nonzero scalar. In particular the separate ordinary test for $r_s=0$ is onto. This last test may impose independent conditions on a disjoint pair of columns.

## 4. Kernel count, including all endpoints

Start with $h=0$. After any prefix of $j<s$ runs the possible output states are exactly the first $u_j=jw\bmod v$ coordinates of $V$, with a unique history for each. Indeed from a first-$u$ state the next prefix run has length $k$ if $u+w<v$; the two complementary weighted shifts injectively give the first $u+w$ coordinates. Otherwise the run has length $k+1$, leaving only the intersection with the last $w$ coordinates and shifting that intersection bijectively to the first $u+w-v$. This includes equality. For $w=0$ the prefix remains zero.

Write $u=u_{s-1}$, with $u_0=0$, and $r=r_s$. Then
$$
 s\ell-nv=u+\ell-(r+1)v.
$$
If $r=0$, the prefix has nullity $u$ and the disjoint ordinary system nullity $2\ell-p=\ell-v$, as required. If $1\le r<k$, the input $h$ ranges over $u$ dimensions and its history is unique. The moment equations for fixed input leave $p-(r+1)v$ parameters and the terminal output removes exactly $v$ of those by the last transition rule. The resulting nullity is $u+\ell-(r+1)v\ge0$. If $r=k$, before the terminal condition there are $u+w$ parameters. Output has rank $\min(v,u+w)$: the free $w$ variables cover the first $w$ entries and up to $v-w$ of the input variables cover consecutive subsequent entries. This gives $[u+w-v]_+$ as required. For $r\ge k+1$ the terminal condition kills every state: for $k+1$ the output is injective on the allowed inputs, and for larger lengths the state is already zero. The required nullity is zero too.

Thus the limiting system attains the elementary bound. Both limiting steps, in reverse order, yield the corresponding nonempty rank open for actual normalized rows. This proves the theorem.

**Sector application.** In a genuinely isolated cluster of $p$ labels using middle-column pooling, the old $p\ge3\ell,\ \ell\ge d+2$ gate may be replaced by
$p\ge \ell,\qquad p\ge\left\lceil p(d+1)/\ell\right\rceil+3.$
for the same two private/fractional middle ranks. Indeed apply the theorem with $M=p$ and the working local middle sizes $\lfloor p(d+1)/\ell\rfloor,\lceil p(d+1)/\ell\rceil$, ignoring size zero. If only whole private columns are needed, use their actual capped sizes. This does not assert that the global allocation always exists or that tests in nonisolated clusters are automatically independent.
