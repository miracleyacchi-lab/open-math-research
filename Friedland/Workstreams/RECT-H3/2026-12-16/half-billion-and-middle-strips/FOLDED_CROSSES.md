# Generic full tangent images with the mandatory crosses retained

**M.** In the strict rectangular H3 range, all formats satisfying
$$
        a\ge26,\qquad b\ge a^2,\qquad Q=E/L\le a/4
$$
have full genuine critical tangent rank and hence the bounded integer witness. There is no additional lower bound on $Q$, parity, contact rank, aspect or critical slack. More generally §§1–4 give an individual sufficient criterion with no minimum $a$. The proof constructs a quotient by actual independent rank-one products. It does **not** replace the full tangent planes by independent Grassmannian planes, which would be false when they share mandatory cross vectors.

Inputs in Friedland/Workstreams/RECT-H3 at c4d230998d81df0fa3472ba8ca5e3970793d72d1, under 2026-12-16: affine-fiber-and-split-global-ranks/CONTACT_FLAG.md and its contact dependencies, exact-contact-flags-and-additive-band/EXACT_CONTACT_FLAG.md, inclusive-boundary-and-narrower-box/{PROOF,FULL_MULTIBATCH}.md for the small upper-end strip and actual batch tests, and the archived short and diagonal results. The construction of §§1–3 is independent of their special response layouts.

Work over $\mathbb C$. Let $Y$ have dimension $b$, put $A=a-1,\ B=b-1,\ L=A+B,\ r=R,\ E=ab-r$, and $V$ of dimension $E$. After the known cases we need only $c>L$, $E>L$. The radial quotient is by the $r$ pair products, and the full pair tangent at a marked pair is the sum of the two arms modulo its radial line.

## 1. A rank-one spanning fact

A general linear map $\psi:\mathbb C^s\otimes Y\to\mathbb C^d$, $1\le d\le b$, has kernel spanned by products $\lambda\otimes u$ with $\sum_i\lambda_i=1$. For $s=1$ this is immediate. For $s=2$ we can take a general map of the form $[F,G]$ by first taking $b$-row square blocks then projecting onto $d$ rows. Before projection $F$ is invertible and $F^{-1}G$ has an eigenbasis with eigenvalues different from $1$. The $b$ corresponding products $(-\theta,1)\otimes u$ give a basis of the kernel and can be rescaled as required. The projected kernel is obtained by adjoining the first-coordinate products mapping onto the kernel of the projection. Since taking the first $d$ rows is dominant, the claim holds for a general $d$-row pair. For any $s\ge2$ use each pair consisting of block one and one other block. Their kernels span the whole kernel: eliminate every component after the first using surjectivity of the first block. All pair conditions hold simultaneously. This proves the fact.

## 2. Prescribing the images of full tangent domains

Take integers
$$
 h=\lceil E/b\rceil,\qquad h+1\le k\le a,\qquad n=(k-1)b-E .
$$
Assume
$$
 b\ge k(h+1),\qquad
        (a-k)\left\lfloor\frac{b-k(h+1)}h\right\rfloor\ge n .     \tag{1}
$$
Fix the first $k$ pairs to be $e_i\otimes y_i$ for independent lists of first and second marks. Extend each to a basis. Let $\mathcal D$ be the sum of their full pair tangent domains modulo the $k$ selected radials. Thus it has coordinate basis the non-diagonal cells in the first $k$ rows or the first $k$ columns; specifically each domain $\mathcal D_i$ has $L$ cells, with cell $(i,j)$ shared by $i,j$ if $i\ne j\le k$. We claim:

> For all basis-invariant incidence tests on the indicated domain images that are also invariant under arbitrary reparametrizations of the first $k$ row arms fixing the selected columns pointwise, the images in the genuine generic radial quotient can be tested using a **general linear map** $\mathcal D\to V$. The reparametrizations preserve the individual $\mathcal D_i$ and all mutual cross cells.

Here are the construction and precise dominance justification. Write the desired quotient on the first $k$ rows as $F=(F_1,\ldots,F_k)$, $F_i:Y\to V$, $F_i y_i=0$. The other prescribed cells are arbitrary vectors $C_{ji}\in V$ for $k<j\le a$, $1\le i\le k$. Put $Y_s=\langle y_1,\dots,y_k\rangle$ and choose a complement $Y_0$.

### 2.1. Align one free kernel layer

It suffices to take $F$ general subject to killing both the selected radials and $(e_1+\cdots+e_k)\otimes Y_0$. Indeed a general $F$ killing only the selected radials is onto, and its kernel modulo them is a general subspace of dimension $kb-k-E=b-k+n$. Its projection from each of the $k$ coordinates onto $Y/Y_s$ is onto: each projection of the ambient quotient is onto, and $b-k+n\ge b-k$. A general $(b-k)$-plane inside that kernel therefore projects isomorphically in all $k$ coordinates simultaneously. Lift a basis to vectors in the kernel. On each $Y$ separately the transformation fixing $Y_s$ and sending the chosen $Y_0$ basis to the corresponding coordinate vectors is invertible. Precomposing $F_i$ by these transformations achieves the normalization without changing any $F_iY$ or any $F_i y_j$. Equivalently the normalized linear parameter space times these change-of-basis groups dominates the original space. Dense choices after normalization still give dense images after allowing the groups.

Write $W\subset Y^k$ for the kernel of summation. The selected radials and the normalized diagonal products give a $b$-plane complementary to $W$, since summation on them identifies the first $k$ directions with $Y_s$ and the rest with $kY_0$. Thus the restriction $F|_W$ is an arbitrary general linear map. In coordinates $w_1,\ldots,w_{k-1}$ on $W$ its blocks are $F_i-F_k$, and the remaining kernel has dimension $n$.

### 2.2. Fold the remaining relations to $h$ slots apiece

The first $h-1$ of these difference blocks jointly give an injection. Quotient $V$ by its image. The remaining $k-h$ blocks are a general map to a space of dimension $d=E-(h-1)b\in[1,b]$. By §1 the kernel there is spanned by products $\lambda\otimes u$, $\sum_{i=h}^{k-1}\lambda_i=1$. Each such vector has a unique lift to the entire kernel of $F|_W$, of the form
$$
   v=(w_1,\dots,w_{h-1},\lambda_h u,\ldots,\lambda_{k-1}u,w_k),
                  \qquad w_k=-u-\sum_{i<h}w_i .
$$
Choose $n$ such vectors giving a basis. By (1) distribute them over the $a-k$ additional rows, with at most $\lfloor(b-k(h+1))/h\rfloor$ per row.

For a fixed additional row $j$, require for each assigned relation that its row map $G_j:Y\to V$ satisfy
$$
    G_j w_i=F_i w_i\ (i<h),\qquad
    G_j u=\sum_{i=h}^{k-1}\lambda_i F_i u .
$$
These use $h$ domain slots. They imply $G_j w_k=F_k w_k$ by the relation. The $h$ slots give genuine radial products with first factors $e_j-e_i$ and $e_j-\sum_{i=h}^{k-1}\lambda_i e_i$ respectively. The further product $(e_j-e_k)\otimes w_k$ is also radial. Summing this product and the $h$ preceding ones yields $-v$ supported on the first $k$ rows.

For each prescribed $C_{jl}$, $1\le l\le k$, take $h$ further vectors $u_{li}\in Y$ and set $u_{l0}=y_l-\sum_{i=1}^h u_{li}$. Require
$$
   G_j u_{li}=F_i u_{li}\ (1\le i\le h),\qquad G_j u_{l0}=F_k u_{l0}.
$$
Then
$$
 G_j y_l=F_k y_l+\sum_{i=1}^h(F_i-F_k)u_{li}=C_{jl}
$$
can be prescribed generically because these $h$ difference blocks jointly surject. This uses $k(h+1)$ slots and corresponding genuine products.

### 2.3. Why all slot and prescription conditions hold at once

The folded basis vectors are not being assumed independently sampled **after** $F$ is fixed. To justify the open conditions, first parametrize $n$ folded vectors by arbitrary $w_i,u,\lambda$ as displayed, with $\sum\lambda_i=1$ in each, restricting to the open of independence in $W$. This parameter space is irreducible and nonempty by §1. Adjoin a general isomorphism of $W$ modulo their span onto $V$ and extend by zero on the normalized complementary $b$-plane. This is an irreducible isomorphism bundle, dominant onto normalized $F$ by §2.2. On the original vector parameter space, within each additional row the slots $w_i,u$ are independent jointly with $y_1,\ldots,y_k$ on a nonempty open, simply by the free vector parameters and (1). This condition therefore holds simultaneously with independence of the $n$ relations and genericity of the map. Append the free $u_{li}$ for each row. Replacing $y_l$ by $u_{l0}$ does not change independence of this slot list. The resulting affine prescription map to $(F,C)$ is dominant before imposing the open slot conditions by surjectivity of the $h$ blocks; hence it remains dominant after imposing them. Complete each slot list to a basis of $Y$, setting $G_j=0$ on the added slots and using the corresponding radial products.

The $b$ normalized products on the first rows, all $b(a-k)$ private slot products, and the $n$ extra products form a basis of the total kernel. Indeed projecting onto the private rows proves independence of the slot products modulo the first rows, and eliminating those rows in the extra products produces the independent $v$ modulo the normalized $b$-plane. Their total number is $b+b(a-k)+n=ab-E$. In particular all $k$ selected radials belong to the basis, which consists of literal products.

Finally, on the open of independent radial products and independent selected lists the quotient, with a choice of basis, is a regular map in local charts. Normalize the selected marks and allow the row reparametrizations in §2.1 on the **recorded** map $\mathcal D\to V$. The construction proves that these records have dense image. Hence a generic obstruction invariant under the indicated reparametrizations gives the corresponding incidence for a general map on $\mathcal D$. This is a dominance statement, not an assumption that auxiliary contact data persist at a specialization.

## 3. Incidence cost with mandatory cross cells

Use the genuine contact notation of CONTACT_FLAG:
$$
 S=\sum J_i,\quad H=\dim S,\quad Z=S^\perp,\quad p_Z=E-H,\quad
 g=\dim(Z\cap K_i)=p_Z-w,\quad m=\dim J_i>0,\quad
 u=m+j=L-w,\quad j\ge0,\ w>0 .
$$
In either support the genuine preimage of $S$ in a projective pair tangent is the contact preimage $B_i$ of dimension $u$; at full support use $c-w\ge c-L+1>1$. Under (1) every generic defect satisfies
$$
 \begin{cases}
    k u g\le H p_Z,&u\le b-k,\\
    k(u-k+1)g\le H p_Z,&u>b-k .
 \end{cases}                                                  \tag{2}
$$

For the first line the $B_i$ of the selected marks are independent as subspaces of $\mathcal D$ **before** the radial quotient by the other products. To see this, their second projections have dimension at most $u\le b-k$. Modulo the second mark at $i$, some $k-1$ other second marks are independent modulo that projection because the whole other list spans. The rank for every such subset is the same generically by permutation symmetry fixing $i$ in the genuine incidence. In a relation project modulo the selected second marks and use independence of the first marks. Each second velocity thus lies in the selected span and hence vanishes projectively. The independent second marks then force all first velocities to vanish. This independence is invariant under the recorded reparametrizations (they come from a single automorphism of $\mathcal D$ fixing the crosses).

For a general map on $\mathcal D$, an $H$-plane $S$ and independent choices of $u$-planes inside the $k$ domains cost at most $Hp_Z+ku(L-u)$ dimensions. Mapping their sum into $S$ costs $kup_Z$ constraints because the sum is direct. Since $p_Z-L+u=g$, dominance yields the first inequality.

For the second line choose instead a $p_Z$-plane $Z\subset V^*$ and inside it $k$ planes of dimension $g$. Require every cell of domain $i$ to be annihilated by the corresponding plane. Each unshared cell costs $g$ and a shared cell costs at least $g$ instead of $2g$. There are exactly $k(k-1)$ shared cells, all distinct; no cell belongs to three domains. The total cost is at least $kLg-k(k-1)g$, and the parameter cost is $Hp_Z+kg(p_Z-g)$. This proves the second line. Both incidence counts retain the shared directions and the correct joint domain.

## 4. A scalar exclusion criterion

Write $D=c-L>0,\ U=L/D,\ Q=E/L>1$, and define
$$
 C_0=Q+\frac{Q(1+U)}{Q-1},\qquad
 C_1=Q(1+U)+\frac{Q}{Q-1},\qquad
 W_0=a+k-3 .
$$
In addition to (1), assume $b>2k-2$, $c>W_0$ and
$$
 \begin{split}
 k&> C_s:=\begin{cases}C_0 & Q\le2\text{ or }Q\ge2+U,\\
                   \max(C_0,C_1)&\text{otherwise},\end{cases}\\
 k&> C_b:=\frac{b-k+1}{b-2k+2}
             \left(C_0+\frac{(Q-1)W_0}{c-W_0}\right).
 \end{split}                                                   \tag{3}
$$
Then H3 holds.

For the proof, we first establish
$$
        (c-w)H\le(r-w)m-\nu-\sigma,\qquad
        (c-w)g\ge (Q-1)D w .                                  \tag{4}
$$
The exact contact bound gives
$\dim\sum (Z\cap K_i)\otimes J_i\le rm-\nu-\sigma+(p_Z-c)H$.
This sum has dimension at least $gH+wm$: select $w$ labels whose $F_i=Tz_i$ span a $w$-plane complementary inside $Z$ to every outside $Z\cap K_j$. Indeed the other third marks span the third axis ($r-1\ge c$), and the derivative images of $P=\operatorname{im}T$ and $Z$ agree at $j$. Thus some $w$ of their $F_i$ suffice modulo $Z\cap K_j$, and every prescribed subset works generically by permutation symmetry and simultaneous rank opens. The outside contact directions span $S$ by the same symmetry since $r-w\ge H$ ($r>E$, $w\le p_Z$). Projecting modulo the selected plane therefore yields $gH$ dimensions and the kernel contains the $wm$ selected tensor directions. This proves the first inequality of (4). Insert $g=E-H-w$, $m=L-w-j$, $rL=cE+\sigma$ to obtain
$(c-w)g\ge (r-E-D)w+(r-w)j+\nu\ge(Q-1)Dw$.
In particular $g>0$.

Setting $x=c-w\in[D,c]$, the first bound in (4) and $m\le L$ imply
$$
 \frac{H p_Z}{mg}
 \le \left(1+\frac{(Q-1)c}{x}\right)
      \left(1+\frac{x}{(Q-1)D}\right)=:B(x).
$$
This convex function has endpoint values $C_1,C_0$ at $D,c$. Its larger endpoint is $C_0$ for $Q\le2$. Also
$B(x)-C_0=w((Q-1)/x-1/((Q-1)D))$.

If $u>b-k$ then $w\le W_0$, so the second line of (2) gives $k\le C_b$ by $m\le u$ and $u\ge b-k+1$. If $u\le b-k$, the first line gives $k\le\max(C_0,C_1)$. To improve this for $Q\ge2+U$, note $\lceil E/B\rceil\le k$ by $E\le(k-1)b$ and $k\le b$. Thus $m\le b-k$ gives the exact small-contact flag with zero projection loss. Its finite inequalities give $H/m\le Q+w/D$ and $p_Z/w\ge Q-m/D\ge Q-U+w/D$. With $v=w/D$,
$$
 \frac{H p_Z}{mg}\le
         (Q+v)\frac{Q-U+v}{Q-1-U+v},\qquad 0\le v\le U .
$$
The right side is convex (a linear term plus a positive reciprocal). Its endpoint values are $Q(Q-U)/(Q-1-U)$ and $C_0$; the former is at most the latter for $Q\ge2+U$. This proves $k\le C_s$ in the small case as well, completing the criterion.

## 5. Uniform application for $a\ge26,\ b\ge a^2,\ Q\le a/4$

Assume $D>0$ and $Q>1$ after known cases. With $\chi=Q(1+(a-2)/b)+1/b$ the floor gives
$$
       U<\chi/(a-2\chi)\le .54,\qquad c=(1+1/U)L>2.85b .
$$
Indeed $\chi/a\le(1+24/676)/4+1/26^3<.259$. Also $h\le Q+1.25$.

### 5.1. $1<Q\le1.25$

Use the genuine FULL_MULTIBATCH construction with its notation $d=E-b,\ f=E-L$, $\delta=d/b$. Put $y=Q-1$. The archived high-ratio strip already covers $\delta\le.076$. Otherwise $1.076<(1+y)(1+(a-2)/b)\le1.295$, so $y>.034$. Here $E<c$ and $\alpha=1-L/c>.94$ by the same floor with $Q\le1.25$.

Take twelve batches; $25\le a$. Put $t=\lfloor(b-2d-1)/(d+12)\rfloor$, $t_1=t+1$, $t_2=\cdots=t_{12}=t$, $k=12t+1$. Then $b-k\ge(t+2)d$ ensures all three input conditions of FULL_MULTIBATCH (1), and $t\ge1$ since $\delta\le.295$, $b\ge676$. If $y<.13$ we even have $\delta<.171$ and $t\ge3$. The genuine Schubert bound (9) there requires
$$
                k y\alpha < (1+y\alpha)(1+y)\le(1+y)^2 .
$$
For $.13\le y\le.25$ this contradicts $13(.13)(.94)>1.25^2$. Otherwise use $k\ge37$, $37(.034)(.94)>(1.034)^2$ and monotonicity of $y/(1+y)^2$ on $0<y<1$.

### 5.2. $1.25\le Q\le7$

For each of the following closed intervals the constants are upper bounds on $U,h,C_s,C_b$ respectively; $a_*$ is a lower bound for $a$ and the last entry is a lower bound for the row margin
$(a-k)(1-(k(h+1)+h)/b)-h(k-1-Q)$.
$$
\begin{array}{c|c|c|c|c|c|c|c}
 Q & a_* &k&U_*&h_*&C_s\le&C_b\le&\text{margin}\ge\\ \hline
 [1.25,2]&26&7&.10&3&6.75&6.82&3.87\\
 [2,4]&26&6&.236&5&5.648&5.72&3.78\\
 [4,5]&26&7&.334&6&6.668&6.78&5.45\\
 [5,6]&26&8&.46&7&7.752&7.91&2.10\\
 [6,6.75]&26&9&.54&7&8.558&8.76&1.01\\
 [6.75,7]&27&9&.54&8&8.797&8.994&5.80
\end{array}
$$
For reproducibility, use the interval right endpoint $R'$ for $h_*=\lceil R'(1+(a_*-2)/a_*^2)\rceil$. Bound $U$ by the minimum of $.54$ and $\chi_*/(a_*-2\chi_*)$ using $\chi_*=R'(1+(a_*-2)/a_*^2)+1/a_*^2$. For $C_0$ take the larger endpoint at $U_*$ by convexity, keeping unrounded rationals; $C_1$ can matter only on $2<Q<2+U$ in the second row, where $Q(1+U)+Q/(Q-1)\le2.236(1.236)+2<5.648$. For $C_b$ use $b=a_*^2$ and
$$
 \frac{W_0}{c-W_0}\le
 \frac{a_*+k-3}{(1+1/U_*)a_*^2-(a_*+k-3)}
$$
with multiplier $R'-1$. For the margin use the left endpoint, $h_*$, $a_*$ and $b=a_*^2$. Its positivity suffices for (1) by $\lfloor v\rfloor\ge v-1$ and $E/b\ge Q$. Thus (1) and (3) hold without enumerating integer formats.

### 5.3. $Q\ge7$

Take $k=\lceil Q\rceil+2$. Since $h\le\lceil Q+.25\rceil$, $k\ge h+1$. Here $W_0\le a+Q\le1.25a$. Using $c>2.85b$ and $a\ge4Q\ge28$ gives
$$
 \frac{W_0}{c-W_0}\le\frac{1.25}{(2.85-1.25/28)a}<\frac{.112}Q .
$$
Consequently $C_s=C_0$ and
$$
 C_b\le Q+s(Q)+\frac{Q+2}{16Q^2-2Q-4}(Q+s(Q)),
 \qquad s(Q)=1.54\,\frac Q{Q-1}+.112\,\frac{Q-1}Q .
$$
Here $s$ decreases, as do the two summands of the last term after distributing over $Q+s(Q)$ (divide each fraction by $Q^2$). Thus $C_b-Q$ is at most the displayed upper bound minus $Q$ at $Q=7$, which is $<1.998$. Hence (3).

For the row margin write $p=\lfloor Q\rfloor$, $v=Q-p$. If $v\le .75$, $h\le p+1$ and $k\le p+3$. Thus
$$
 (k(h+1)+h)/b\le(p^2+6p+7)/(16p^2)\le1/8.
$$
If $v>0$ then $a\ge4p+1$, and if $v=0$ then $k=p+2$, so in either case $a-k\ge3p-2$. Therefore $(a-k)(1-1/8)\ge2(p+1)\ge h(k-1-Q)$ for $p\ge7$. If $v>.75$, use $h\le p+2$, $(k(h+1)+h)/b\le(p^2+7p+11)/(16p^2)<.14$ and $.86(3p-3)>1.25(p+2)\ge h(k-1-Q)$. This proves (1).

We have excluded generic defect throughout the stated region using actual quotient and tangent tests. A full determinant minor in the literal tangent map has integer coefficients and degree at most $2abc$; repeated univariate interpolation yields the official bounded witness in $\{0,\ldots,2abc\}$.

**O.** Conditions (1),(3) need not hold everywhere. This proof alone does not handle the whole upper-$Q$ region, small first axes or narrow widths. It makes no formal acceptance claim.
