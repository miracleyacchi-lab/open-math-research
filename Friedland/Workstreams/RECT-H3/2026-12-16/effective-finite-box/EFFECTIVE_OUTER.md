# An effective outer width for the long-third branch

**M.** For every strict $a\ge5$, $c>L$, the actual tangent rank is full and the bounded H3 grid witness exists if
$$
                        b\ \ge\ (100a)^{12}.                 \tag{1}
$$
This deliberately coarse polynomial bound does not use an unspecified “sufficiently large” constant. The proof below replaces each limiting step in the fixed-axis exclusion by finite inequalities. The bound is not meant to make a naive exhaustive search practical. The four-row theorem is separate.

Inputs: the factor and degree arguments of LINEAR_NODAL.md and ASYMMETRIC_NODAL.md, including the two-point interpolation in the latter; the score and disjoint-node lemmas of NODAL_GAUGE.md; the five-row construction of FIVE_ROW.md; the finite inequality (1) of OLD_CODE_GROWTH.md; the true contact identities in LIFTS.md, uniform-high-rank-contact/PROOF.md and CONTACT_FLAG.md; AXIS_SUM.md and the $E-L\le9$ closures; and [NEAR_DIAGONAL.md](https://github.com/miracleyacchi-lab/open-math-research/blob/2949943d2d428b55c6f4ac365e9f306900a60bf3/Friedland/Workstreams/RECT-H3/2026-12-16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md). No asymptotic version of any input is assumed.

## 1. A lower bound for the contact span and the low-ratio branch

Suppose there is a generic defect. Write $r=R$, $A=a-1$, $d=E-b$ (not $E-L$), $\delta=d/b$, $\beta=(c-b)/b$. We have $r>ab/2$ and $E=b+d$. The sum-of-axes theorem and the small $E-L$ closures imply $d>\sqrt b$. Since $E=\lfloor abL/(L+c)\rfloor$, for some $0\le\theta<1$,
$$
       c/L=a/(1+\delta+\theta/b)-1.
$$
Use the contact notation $m,H,w,\nu$ of CONTACT_FLAG.md. We will use $(c-w)H\le rm$ and $m\le L-z$ for the marked first-slice rank $z$.

In fact
$$
                 H\ \ge\ \frac{d}{20a^2 b^{1/A}}-a.         \tag{2}
$$
For $H>b/8$ this follows from $d<ab$. Otherwise use OLD_CODE_GROWTH.md with $\rho=\lfloor b/4\rfloor\ge b/5$. Its size hypotheses hold since $H+\rho\le\lfloor b/2\rfloor$ and $r>ab/2$. Its empty-column number $\lfloor d/A\rfloor$ is at least $d/a$ by $d>\sqrt b$. Its integer $n$ is at most $\lceil(A!\cdot2\rho)^{1/A}\rceil\le a b^{1/A}$ since $\binom{n+A}A\ge n^A/A!$. Use $2^{1/n}-1\ge(\log 2)/n$, $w\le L=b-1+A$ and $1+L/\rho<8$ there to get (2). In particular $H>200a$ by (1) and $1/2-1/A\ge1/4$.

For $\delta\le19/250$ put $u=E/L-1>0$, $\alpha=1-L/c>29/40$ by the formula above. Here $p\le E<c$. We recall why the two strict movement bounds in FIVE_ROW.md apply without a hidden size cutoff. The proper-support contact identities give $H=E-p$, $p=w+s_P$, $s_P=\dim P_i$ and
$$
       \dim\sum_i P_i\otimes J_i=rm-\nu-\sigma-(c-p)H .
$$
That dimension is at least $s_P H+wm$: take $w$ labels, whose $F_i=Tz_i$ span a $w$-space $C_0$ complementary to each outside $P_j$. Indeed, the outside-of-$j$ vectors span $P$ by genericity of the $z_i$ (there are at least $c$ of them), so some such $w$ vectors suffice modulo $P_j$, hence any prescribed $w$ do by simultaneous permutation symmetry of the ranks. The remaining $J_j$ span $S$ since $r-w\ge H$ and every set of at least $H$ planes spans by the same symmetry. Projecting to $P/C_0$ therefore gives $s_P H$ dimensions and the kernel contains the selected $F_i\otimes J_i$ giving $wm$ more. Thus
$$
 (c-w)(H-m)<(r-c)m-\sigma\le cum,
 \quad H-m<um/\alpha,\quad
 s_P\ge uL-(H-m) >u w\alpha .
$$
For the last inequality use $m\le L-w$ in $cum/(c-w)$. Consequently $m>100a$, $M/m\ge1-(a-1)/m>.99$ with $M=\dim(S\cap U_i)$.

The five-row construction applies since $b\ge3d+1$. Take its $k=t_1+t_2$. The exact floor bounds give
$$
 ku\ge(2-4\delta-2/b)\left(1-\frac{a-1}{d+1}\right)
           \big/(1+(a-2)/b)>1.69 .
$$
Thus $ku(M/m)\alpha>1.69\cdot.99\cdot.725>1.21$ but $(1+u/\alpha)(1+u\alpha)<1.19$, contradicting the finite Schubert inequality (3) in FIVE_ROW.md.

## 2. Finite nodal notation for $\delta>19/250$

Use the one-group factorization of ASYMMETRIC_NODAL.md with
$$
  s=\lfloor r/b\rfloor,\quad t=a-1-s,\quad F=r/b-s,\quad
  N=a+s-1,\quad h_c=\lfloor r/c\rfloor.
$$
Here $s\ge\lfloor a/2\rfloor\ge2$, $t\ge1$, $h_c\ge1$ since $r>c$. We use its finite count, not its asymptotic hypotheses: the degree and evaluation conditions there only require these integer bounds. To avoid a naming conflict, $k$ from now on is the nonzero normal rank of the nodal polynomial, $K=k/b$, $\lambda=1-K$, $y=(s-1)\lambda$. With the same $\ell,\tau,X,D$ as there we have
$$
  \ell+\tau\le1,\quad D\ge t\tau,\quad
  D\ge\max(0,1-(1-F)/K),\quad X\le(s-h_c)\tau.
$$
The last bound follows from $d_i\le N-h_c$; $h_c\le s$ since $c\ge b$. In particular the unrelaxed count gives
$$
 \begin{aligned}
   \Psi+\lambda(h_c-1)\tau &< C,\qquad C=2a^2/b,\\
   \Psi &= y(1-\ell-\tau)+\beta(\ell+D-F)+K\ell^2 .
 \end{aligned}                                                \tag{4}
$$
Indeed $(a-2)r/b+2N<2a^2$. Write $\Delta=s-1-\beta$. When $y\le\beta$ and $\Delta>0$ the same decomposition as in §2 of ASYMMETRIC_NODAL.md gives
$$
 \Psi\ge \Delta\lambda\min(1,(1-F)/K)+y(D-\tau).
                                                                  \tag{5}
$$
When $y>\beta$ we have exactly
$$
 \Psi=(y-\beta)(1-\ell-\tau)+\beta(1-F+D-\tau)+K\ell^2 .        \tag{6}
$$
In either case $k-z\le Nk/r<4$.

## 3. Very near the diagonal: $\beta<1/(10a)$

We have $a/2<r/b<a/2+.026$ and $a/2-.04<r/c<a/2$. For the lower $r/c$ bound use $r/c\ge a/(2+\beta+(a-2)/b)$; the strict upper follows from $r/c<ab/(L+c)+1/c$ and $L+c>2b+2(a-2)$. Thus $s=\lfloor a/2\rfloor$, $h_c=t\ge2$ and $F\le.526$.

We also have $\ell\le s/(s+1)$. To verify this extra finite fact, take a reduced basis of the polynomial row module in the rational row span of $V(T)$ satisfying all third-label sample tests, just as for $U(T)$ in LINEAR_NODAL.md. It has row degrees at least $h_c$ and is full at the nodes by the same divide-out argument. Write $V(T)=P(T)V_{\min}(T)$ with $P$ a square polynomial matrix of nonzero determinant. By the leading-row property $\deg P_{ij}$ is at most $N-d_i$ minus row degree $j$ of $V_{\min}$. Hence
$$
            \deg\det P\le k(N-s-h_c)=ks .
$$
The determinant vanishes to order at least $l=k\ell$ at each of the $s+1$ nodes by the common node rank. This proves the bound.

If $y\le\beta$, (5) gives $\Psi\ge\lambda/6$. If $\beta<y\le2\beta$, use $\beta(1-F)\ge y(1-F)/2$ in (6) with the same conclusion. When $y>2\beta$, the left of (4) is at least
$$
  \lambda\left[\tfrac{s-1}2(1-\ell-\tau)+(t-1)\tau\right]
        \ge\lambda\,\frac{s-1}{2(s+1)}\ge\lambda/6 .
$$
Therefore $b-k<12a^2$ and $m\le L-z<14a^2$.

Here $d\ge ab/4$, since $E/b>a/2-.026$ and $a\ge5$. By (2), $H\ge b^{1-1/A}/(100a)$. So for $T_0=c-L$ the contact estimate gives
$$
          T_0\le c-w\le rm/H\le 1400a^4 b^{1/A}.
$$
It follows that $(aT_0-1)(2a-4+T_0)\le4\cdot10^6 a^9 b^{2/A}<2b$. For the last inequality use (1): for $5\le a\le8$ we have $b^{1-2/A}\ge(100a)^6$, and for $a\ge9$ we have $b^{1-2/A}\ge(100a)^9$. This is precisely the sufficient inequality in NEAR_DIAGONAL.md.

## 4. Off the diagonal: $\beta\ge1/(10a)$

Since $d>.076b$, (2) gives $H\ge b^{3/4}/(500a^2)$. Then $c-w\ge c-L\ge b/(20a)$ gives
$$
                m\ge b^{3/4}/(10000a^4)>10^6 a^3 .          \tag{7}
$$
We will show that the nodal count instead forces $b-k\le3000a^2$.

### 4a. The ordinary score: $\Delta\ge .01$

If $1-F\ge.076$, (5) gives $\lambda<3000a^2/b$ when $y\le\beta$, and (6) excludes $y>\beta$ since $\Psi\ge.076/(10a)>C$. Suppose now $1-F<.076$. Then $t\ge2$ since $\delta=t-F>.076$. If $y\le\beta$ and $D\ge1/2$, (5) gives $\Psi\ge y/4$ since $D-\tau\ge D/2$. If $D<1/2$, then $K<2(1-F)$ so (5) gives $\Psi\ge.005\lambda$. Both imply the claimed bound.

If $y>\beta$, (6) implies
$$
     D<40a^3/b,\qquad 1-F<20a^3/b,\qquad K<40a^3/b.
$$
Indeed $D-\tau\ge D/2$ and now $D<1/2$. Hence $y-\beta=\Delta-(s-1)K>.005$ and $1-\ell\le400a^2/b+D/2\le100a^3/b$. Thus $kD<1$, $k(1-\ell)<1$. Integrality forces every $d_i=s$ and $l=k$.

For clarity, the collapsed-node-product exclusion of ASYMMETRIC_NODAL.md §3 applies numerically here. Its dimensions satisfy
$$
    k\le40a^3,\quad D_b=(s+1)b-r\le20a^3,\quad
    D_c=tc-r\le21a^4.
$$
Use $r/b+r/c\ge a-a^2/b$ and $c<ab$ for the last inequality. The two-point interpolation construction has enough spare coordinates since $2D_b<b$ and $2D_c<c$, and $k(D_b+D_c)<1000a^7<r$. Its additional genuine first-arm equation at each label therefore contradicts dominance.

### 4b. The gauge score: $\Delta<.01$

Necessarily $t=1$. Indeed for $t\ge2$ we have $a\ge2t+1$ and
$$
  \Delta\ge a-t-a/t-a^2/b\ge t-1-1/t-a^2/b>.01
$$
by $1+\delta=t+1-F>t$. With $s=a-2$, $h=s-1$, put $\beta_0=(s-2\delta)/(1+\delta)$. The exact ratio gives $|\beta-\beta_0|\le a^2/b$. Since $\Delta<.01$, we have $(s+1)\delta<1.021$, hence $a\le14$ and $\delta<.256$.

Use the finite gauge estimates (2)–(5) of NODAL_GAUGE.md with its notation $q=K(1-\tau-\ell)$ and $z_0=l/b$. Here $F=1-\delta$ exactly. The improved score $S$ there must satisfy $S<C$. If $\lambda<q$, that proof gives
$$
 SK\ge\lambda[h(1-\delta)-\beta\delta-h^2\delta/4]>.4\lambda
$$
whenever $\lambda>0$. Indeed $\beta\le s+a^2/b$ and $\delta<1.021/(s+1)$; the bound follows by expanding at $s\ge3$ (the smallest lower bound occurs at $s=3$). Thus $b-k<5a^2$.

If $\lambda\ge q$, the case $q\le\delta K/2$ gives $S\ge\beta\delta/2>C$. Otherwise the disjoint-node test with $j=s+1$ for $\delta\le1/(s+1)$ and $j=2$ for larger $\delta$ is permitted because $j\delta\le1$. Its estimate is
$$
       SK\ge q[h(1-\delta)-\beta+\beta j\delta]
                     +z_0(\beta\delta-hq)+z_0^2.              \tag{8}
$$
If $\delta\le1/(s+1)$, the bracket is at least $\Phi_s(\delta)/(1+\delta)-a^2/b>.004$, by $\Phi_s(.076)\ge .00624$ and monotonicity on that interval. Also $\beta\ge h-a^2/b$, so the remaining terms after division by $K$ are at least $-a^2/b$. This gives $S>.004\delta/2-a^2/b>C$. If $\delta>1/(s+1)$, the bracket is at least $h\delta-a^2/b$ because $\beta_0<h$ and $1-2\delta>0$. Here $\beta>h-.01$ gives $S\ge\delta(h\delta-a^2/b)/2-.01\delta>C$. Both alternatives are impossible.

In every off-diagonal case either the incidence was impossible or $b-z\le3000a^2+4$, contrary to (7) and $m\le L-z$. This finishes the effective proof. The resulting actual full minor of degree at most $2abc$ gives the official integer-grid witness by repeated univariate interpolation. No finite-field experiment is used as a general rank proof.
