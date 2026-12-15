# Both small first axes through $E=2b$: charging the moving annihilator

**M+C.** In strict rectangular H3, for $a=5,6$ the actual critical tangent rank is full at every $E\le2b$. The corresponding nonzero minor supplies the bounded integer witness. This proof uses two fixed auxiliary scalar quotients over $\mathbf Q$, verified by reduction at 1009, and an exact integer sieve for a bounded set of parameters. It does not replace a general rank assertion with a finite experiment.

Use the recorded $2E\le3b$ theorem and the complete small-width windows $a=5,\ b\le40$ and $a=6,\ b\le30$. The short and diagonal regions are already settled. We need only
$$
 a=5,\ b\ge41\quad\text{or}\quad a=6,\ b\ge31,\qquad
 c>L=a+b-2,\qquad 3b/2<E\le2b .                                \tag{1}
$$
Write $r=R,\ \sigma=rL-cE,\ d=E-b,\ \delta=d/b,\ \beta=(c-b)/b,\ Q=E/L,\ u=Q-1,\ \gamma=c/L,\ \alpha=1-1/\gamma$. All vector spaces are complex. We use SHARED_CORE_SEAM §§1–4 for the joint-domain normalization, common core, transverse products and the general form of the scalar-reserve argument; FOLDED_CROSSES §§3–4 for actual contact movement; 2026-12-15/uniform-gale-rank-four-exclusion/HIGHER_RANK.md for the fixed-pair lift derivative; and the finite one-group nodal count of ASYMMETRIC_NODAL §1 with the sample-rank improvement of LINEAR_OUTER §1, recalled below.

## 1. A true joint-domain realization with no spare row

Use $k=p=a$ selected marks and base rows, in the notation of SHARED_CORE_SEAM. Thus the first space $X$ has basis $e_i$ and the second one splits as $Y_0\oplus Y_s$, where $\dim Y_0=b_0=b-a$ and $Y_s$ has basis $y_i$ at the marks. All $a$ selected radials $e_i\otimes y_i$ are required. We realize a general linear map on the joint tangent domain modulo these radials up to the automorphisms of §1 there. In particular every crossed cell is one joint variable, not two independent ones.

Write $V=V'\oplus D_s$, $\dim V=E,\ \dim D_s=t$, and use a scalar map $(C,\psi)$ on $X\otimes Y_s$ with both components zero on the marks. The core maps on $Y_0$ take values in $V'$, with
$$
 E'=E-t=b_0+d_0,\quad V'=V_0\oplus D_0,\qquad
 \dim V_0=b_0,\quad \dim D_0=d_0 .
$$
In both constructions below $0<d_0\le b_0$. Prescribe generic $b_0$-plane images $U_i$ of the core rows in $V'$, taking $U_1=V_0$. As in SHARED_CORE_SEAM §2 choose $F_1:Y_0\to V_0$ an isomorphism and $F_i=(A_i,P)$ onto $U_i$ for $i\ge2$, with common surjection $P:Y_0\to D_0$, such that $F_1$ agrees with $F_2$ on $\ker P$. Then the first two rows span $V'$ and the products $(e_2-e_1)\otimes v$ for a basis of $\ker P$ give their kernel. For each $i\ge3$ an eigenbasis of $F_1^{-1}(A_i-A_2)$ with eigenvalues $\lambda$ adds the genuine products $(e_i-e_2-\lambda e_1)\otimes v$. The core kernel is exhausted by projecting to the successive new rows. The simple-spectrum and isomorphism conditions are simultaneous nonempty opens, as in the cited proof. We will use only open dense choices after imposing linear prescriptions.

### 1.1. Fixed scalar quotients when $a=5$ or $d\ge24$

Set $t=2a$. On $X\otimes Y_s$ fix the quotient $\psi$ by the $a$ diagonal marks and $M=a(a-3)$ additional products $x_j\otimes y'_j$ generated in the replay. The $a^2-2a$ kernel products are independent. Each marked scalar domain of dimension $2a-2$ maps injectively to $D_s$, and its annihilator has dimension two. These $a$ annihilator planes together sum directly to $D_s^*$. The first coordinates $x_{j1}$ and $\mu_j=\sum_{i\ge2}x_{ji}$ are all nonzero.

**C.** For each $a$ start the sequence at $z=1$, replace $z$ by $48271z\bmod2147483647$ before each output, and use $z\bmod1009$ as an ordinary integer. For each of the $M$ products use $a$ successive outputs for $x_j$, then $a$ for $y'_j$, without resetting. The row-major product ranks modulo 1009 are $15,24$ respectively. After appending each marked row and column the ranks are $23,34$ respectively. With zero-based column indices the free pairs for the five augmented systems are
$(22,23),(22,23),(21,23),(21,22),(16,17)$;
for the six systems they are
$(33,34),(33,34),(33,34),(32,34),(32,33),(26,27)$.
Their combined null-vector pivot columns are respectively
$1,2,3,4,5,7,8,9,10,11$ and
$1,2,3,4,5,6,8,9,10,11,12,13$.
The augmented ranks are maximal by the included marks; normalized null vectors lift over the localization at 1009 because the corresponding minors are units there. These ranks therefore imply the claimed characteristic-zero assertions.

Here $d\ge a(a-2)$ by (1) and this case restriction. Thus $a(a-1)+b_0\le E$. For a general original record the unmarked scalar images are independent jointly with the private core cells of any one marked row. Choose a projection $\theta:V\to D_s$ giving the fixed $\psi$ on these scalar cells and killing, in each of the two annihilator coordinates for row $i$, its private core cells. Indeed these $2a$ coordinates are a dual basis, and their extensions can be made independently by the preceding single-row independence. The scalar images already give surjectivity. Each private core projection now belongs to its own scalar tangent image; subtract scalar directions from each private basis vector to kill that projection, a single allowed joint-domain shear fixing all scalar cells. Thus normalized maps with arbitrary scalar lifts $C$ and arbitrary core-row maps to $V'$ dominate the general records after the permitted transformations. Individual core bases can be changed freely; only their image planes need be prescribed.

Here $d_0=d-a\ge M$. Fix the core data above and choose $M$ vectors $v_j\in Y_0$ whose $Pv_j$ are general independent vectors. To prescribe $C(x_j\otimes y'_j)=F_{x_j}v_j$ where $F_x=\sum_i x_iF_i$, the $D_0$ components $\mu_jPv_j$ are already freely general. For the $V_0$ components vary
$$
                         F_1\longmapsto F_1+RP,\quad
                         R\in\operatorname{Hom}(D_0,V_0).
$$
This preserves agreement on $\ker P$. The outputs vary by $x_{j1}RPv_j$, independently arbitrary. The isomorphism and simple-spectrum conditions hold at $R=0$; imposing them as opens on the joint parameter space retains dominance. Here $R$ in this display is an auxiliary linear map, unrelated to the critical rank. The specified scalar products are independent modulo the marks, so these are exactly freely general values of $C$ on them; extend $C$ arbitrarily on a complement.

### 1.2. The smaller six-row widths, $a=6,\ d\le23$

Now take $t=10=2a-2$, allowing a general $\psi$ killing the marks. The marked scalar domains map onto $D_s$ generically, so the same joint shear kills every private core projection without the previous independence requirement. The transverse-product argument of SHARED_CORE_SEAM §3.1 applies on $\mathbf P^5\times\mathbf P^5$ with all ten equations: the original partition of ten nodes into two sets of five and five distinct matched swaps give six marks with independent lists. The original and all 25 single swaps form a transverse product basis. Change bases to the marked diagonals and perturb the permitted system as there. Off the marks each prescribed hyperplane of first factors has no zeros for a generic system: non-marked products lie outside the marked span, so the ten equations cost ten dimensions there, but that hyperplane section has dimension nine. Hence we may take the 20 additional kernel products with
$$
             x_{j1}+x_{j2}\ne0,\qquad
             x_{ji}\ne0\ (3\le i\le6),\qquad \mu_j\ne0 .
$$

Now $d_0=d-4$ and $S_i=U_i\cap V_0$ for $2\le i\le6$ are general subspaces of dimension $b-d-2$. They span $V_0$ since $5(b-d-2)\ge b-6$ for $b\ge31,\ d\le23$. Choose 20 general independent $v_j$ since $b_0\ge25$; the components $\mu_jPv_j$ vary jointly dominantly by surjectivity, even though they need not be independent. For the remaining components vary $F_1,F_2$ by the **same** arbitrary map $Y_0\to S_2$ and vary each $F_i$ for $i\ge3$ by an arbitrary map $Y_0\to S_i$. Agreement on $\ker P$ is preserved. The indicated nonzero coefficients, the spanning property and the independence of the $v_j$ now give arbitrary simultaneous $V_0$ components. The original nonempty rank opens can again be imposed without losing dominance.

In both cases each scalar product now lifts to the genuine kernel product $x_j\otimes(y'_j-v_j)$. The $a$ unaltered diagonal marks and these products are independent modulo the core, supplying precisely $a^2-t$ new radials. Since the quotient is onto, there are exactly $ab-E$ independent kernel products in all. These arguments about dominance use irreducible affine or open parameter spaces over the generic core choices. In §1.2 one may fix any generic permitted $\psi$ and a transverse product basis before the lift argument; this suffices for dominance over all those $\psi$. Thus the generic joint record is realized, including all mandatory crosses.

## 2. Charging the support also at full Gale rank

Use genuine generic-defect notation $P=\operatorname{im}T,\ p=\dim P,\ S=\sum J_i,\ H=\dim S,\ Z=S^\perp,\ p_Z=E-H,\ g=\dim(Z\cap K_i)=p_Z-w$ and $m+j=L-w$. Here $K_i$ is the annihilator of the actual projected pair tangent. We have $P\subset Z$ and $P=Z$ if $p<c$; at $p=c$ the contact refinement applies since $c-w>1$. We use the contact bounds from FOLDED_CROSSES §4:
$$
  (c-w)H\le(r-w)(L-w)-1-\sigma,\qquad
  (c-w)g>(Q-1)(c-L)w .                                      \tag{2}
$$
Also $1\le w<L$ and $1\le g\le f:=E-L$, since $H\ge L-w$.

For fixed genuine pair marks, the family of supports $P$ obtained by varying the Gale matrix and kernel section has dimension at least $\nu+rw-cp$, with $\nu>0$ the conormal nullity. This is the exact derivative rank in HIGHER_RANK: the lift space has dimension $\nu+(r-c)p$, its fixed-support kernel dimension $r(p-w)$, and all these derivatives are realized at fixed pair marks. For each such $P$ there is a corresponding $Z$ of dimension $p_Z$ with the prescribed intersections. Over any fixed $Z$ the choice of $P$ costs at most $p(p_Z-p)$. Subtracting this bound gives at least $\nu+rw-cp_Z$ dimensions of $Z$, since either $P=Z$ or $p=c$.

In the joint domain of §1 the general-map incidence over a $p_Z$-plane $Z$ with $a$ chosen $g$-planes in it therefore yields
$$
      a(L-w)g+\max(0,1+rw-cp_Z)\le p_Z(E-p_Z).                \tag{3}
$$
Indeed each domain costs $Lg$ and the choice of its plane costs $g(p_Z-g)=gw$. There is **no cross loss**: $K_i\cap K_j=0$ at two distinct generic labels because the other $r-2$ products span the $(a-2)(b-2)$ quotient by those two full tangents, using $E\le2b\le2a+2b-6$. Thus on the required open, each shared cell costs $2g$ independent tests. The generic fibre upper bound from this incidence transfers to actual pair marks by §1, because each allowed automorphism preserves the individual tangent-domain images. The moving family lower bound always concerns actual generic data before reparametrization.

Put $x=w/L,\ y=g/w$. From (2), $y>u(\gamma-1)/(\gamma-x)$. If $y\ge u$, then (3) gives
$$
 a< Q^2/u .
$$
Indeed the uncharged bound is $(1+y)(Q-x(1+y))/((1-x)y)\le Q(1+y)/y\le Q^2/u$; at equality $y=u$ the charge is positive by $r\ge cQ$. If $y<u$, the charge is positive, giving
$$
 a<B(x,y):=\frac{(1+y)^2}{y}
                 +\frac{(u-y)(1+y-\gamma)}{(1-x)y}.           \tag{4}
$$
For $1+y>\gamma$, the strict movement inequality gives $(1-x)y>(\gamma-1)(u-y)$, hence
$$
                   B(x,y)<1+1/y+y/\alpha .                  \tag{5}
$$

## 3. Nodal lower bound on $w$

Here $s=\lfloor r/b\rfloor=a-2$, $F=r/b-s=1-\delta$, $N=a+s-1=2a-3$, $h=s-1=a-3$. Use the one-group nodal necessary score with normal rank $k'$ (unrelated to the selected count $a$), $K=k'/b$, $\lambda=1-K$, common node rank $k'(1-\ell)$ and proportion $\tau$ of column degrees at least $a-1$. The capped mean degree excess is exactly $\tau$ since the cap is one. Thus
$$
 \Psi=h\lambda(1-\ell-\tau)+\beta(\ell+\tau-F)+K\ell^2
   < C:=\frac{(a-2)r/b+N}{b},\qquad
 k'-w\le Nk'/r .                                              \tag{6}
$$
Indeed the marked rank $z$ is at most $w$, giving the second bound by the normal-rank loss. In the finite factor count the improved sample cost $2k'r-Nk'$ follows because a nonzero $k'$-minor factors into the two maximal minors; its vanishing order at each sample bounds the **sum** of the two factor rank losses. This explains the single $N$ in (6).

Whenever $\beta\delta\ge C$, the alternative $h\lambda>\beta$ is impossible since then $\Psi\ge\beta\delta$ by $\ell+\tau\le1$. It follows that
$$
          h\lambda-\beta F<C,\qquad (h-\beta)\delta\lambda<C . \tag{7}
$$
The former follows directly from (6); for the latter use the ordinary score decomposition with $\tau\ge1-\delta/K$ as in ASYMMETRIC_NODAL §2 (it is automatic for $h\le\beta$).

## 4. Uniform exclusion for $b\ge100$

By $c/L=a/(1+\delta+\theta/b)-1$, $0\le\theta<1$, we have:
* At $a=5$, $\gamma>1.48$, $\beta<1.404$, $Cb\le17.5$.
* At $a=6$, $\gamma>1.98$, $\beta<2.12$ (a weak inequality would also suffice), $Cb\le27$.

Hence $\beta\delta>C$ and (7) gives $b-k'<59$ or $b-k'<62$ respectively. From (6), $k'-w\le Nk'/r\le N/(a-2)<3$. Thus in either case $x=w/L>.30$. Since $u\ge(50-4)/104>.44$ and $u<1$, $Q^2/u=2+u+1/u<5$ and only (4) remains.

If $1+y>\gamma$, then $y>\gamma-1>.48$ and $y<u\le(b-3)/(b+3)$. In (5) bound $1/\alpha$ by $(3b-1)/(b-2)$, from $\gamma>5/(2+1/b)-1$. The resulting function of $y$ is convex and is less than five at both endpoints $.48,(b-3)/(b+3)$. For the second, clearing positive denominators gives $7b^2-66b+99>0$. This is impossible.

Suppose $1+y\le\gamma$. At $a=6$, replace $x$ by zero in (4), giving $B(x,y)\le Q+\gamma+(Q-\gamma u)/y$. As $y>u\alpha$, $y<u$, this is at most $\max(Q+1/(\alpha u),Q^2/u)$. For $\delta\ge.55$ we have $u\ge51/104>.49$ and $\alpha>.494$; otherwise $\gamma>6/1.56-1$ so $\alpha>.64$. In either range $1+u+1/(\alpha u)<6$ by substitution at the lower endpoints for $u,\alpha$ (it decreases in $u\le1$).

At $a=5$ we keep $x_0=.30$. In (4) we may decrease $x$ to $x_0$. Now
$$
 B(x_0,y)=\frac{Q+\gamma-2x_0-x_0 y+(Q-\gamma u-x_0)/y}{1-x_0}
$$
decreases with $y$, since $\gamma\le5/(1+u)-1$ and
$Q-\gamma u\ge2(1+u)-6+5/(1+u)\ge2\sqrt{10}-6>.30$.
Substitute $y_0=u(\gamma-1)/(\gamma-x_0)<y$. The resulting upper bound is
$$
             1+\frac{\gamma-x_0}{u(\gamma-1)}
                    +\frac{\gamma u}{\gamma-x_0}.           \tag{8}
$$
It decreases in $\gamma$. Put $T=1.04+1.03u$; then $\gamma\ge5/T-1$ by $E/b=(1+u)(1+3/b)$. Also $.456<u<1$. Substituting $5/T-1$ into (8) gives a convex function of $u$ on this interval. Indeed the nonconstant terms become
$$
  \frac{5-(1+x_0)T}{u(5-2T)}+\frac{(5-T)u}{5-(1+x_0)T}.
$$
The first has positive partial-fraction coefficients on $1/u$ and $1/(5-2T)$; the second is affine plus a positive multiple of the reciprocal of $5-(1+x_0)T$. The two endpoint values of (8) are less than $4.89$ and $4.96$ respectively by rational substitution. This again contradicts (4).

## 5. Exact remaining scalar test

For $41\le b<100$ at $a=5$ and $31\le b<100$ at $a=6$, loop through $\lfloor3b/2\rfloor<E\le2b$ and
$$
 \max\left(L+1,\left\lfloor\frac{L(r-1)}{E+1}\right\rfloor+1\right)
 \le c\le \min\left((a-1)(b-1)-1,\left\lfloor\frac{Lr}E\right\rfloor\right).
$$
For $1\le w<L$, (6) implies $k'\le\lfloor wr/(r-N)\rfloor$. Use this upper bound in (7) when eligible, ignoring the second test if $h\le\beta$. Check (2) and (3) for the remaining $w$ and $1\le g\le E-L$, using the integer form of the first inequality of (2). The exact replay gives $3565$ and $4727$ triples respectively, with zero surviving pairs $(w,g)$ in either case. This tests only necessary integer conditions and does not treat a random rank computation as a proof.

The absence of generic defect gives a nonzero full minor of the literal tangent matrix. Its integer coefficients and total degree at most $2abc$ yield the prescribed nonzero specialization on $\{0,\ldots,2abc\}$ by repeated univariate interpolation.
