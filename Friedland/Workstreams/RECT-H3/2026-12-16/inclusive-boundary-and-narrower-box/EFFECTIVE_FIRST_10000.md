# A first-axis threshold of 10,000 by optimized incidence and two-node factors

**M.** In strict rectangular H3 the actual critical tangent map is surjective, and its official bounded integer witness exists, for every
$$
                         a\ge 10000 .
$$
No restriction on the width, third-axis gap, layer, contact or Gale support remains in this range. The changes to the previous effective argument are structural: retain the negative overlap term in sequential incidence, use costly many-test blocks only where the cubic-width reduction forces them to be affordable, switch to saturated two-node factors for the uppermost ratios, and use just four packet classes with a shorter circular Hall radius.

All citations are within Friedland/Workstreams/RECT-H3 at c069511981b6d07b9545068d843f1fb0402af816. Use the inputs enumerated in 2026-12-16/effective-finite-box/EFFECTIVE_FIRST.md, including its **finite** proofs of the contact, Kronecker, selection and lex inequalities, but not its large-axis cutoff. We use in particular the following finite arguments:

* 2026-12-15/linear-50-and-global-negative-packets/{LINEAR_50,LONG_RADIAL,WIDE_FREE}.md and quadratic-aspect-and-primitive-negative-path/QUADRATIC_ASPECT.md (also in 2026-12-15);
* 2026-12-16/affine-fiber-and-split-global-ranks/{GRAPH_QUOTIENTS,CONTACT_FLAG,STATIONARY_FOURIER}.md, exact-contact-flags-and-additive-band/{MATCHED_GRAPHS,EXACT_CONTACT_FLAG,GOLDEN_RATIO,OUTER_CODE,NEAR_DIAGONAL}.md, fixed-axis-and-finite-exception-reduction/LINEAR_NODAL.md, and all-large-first-axes/SECTOR.md (all in 2026-12-16).

We work in characteristic zero. All genericity statements about contact spaces are the genuine ones on the original incidence; test planes are prescribed only at the justified specialization.

## 1. Width reduction

Suppose a generic defect. Set
$$
 A=a-1,\quad B=b-1,\quad X=b/a,\quad N=ab,\quad
 L=A+B,\quad r=R,\quad Q=E/L,\quad d=E-L,\quad D=c-L.
$$
The short, diagonal and small-deficit theorems give $D>0$, $d\ge10$. Thus $r>N/2$ and $1<Q<a/2$. The quadratic-aspect theorem gives $X>3.2$ (indeed $B/a>3.2$, using the same theorem at $X\le3.201$). By LINEAR_50, $ac<50b^2$. Consequently
$$
      Q+1/L>ab/(L+c)>a/(52X).
 \tag{1}
$$
Also, for $Q\ge60$, the canonical index $s$ satisfies $s\ge\lfloor Q\rfloor$, since $f(\lfloor Q\rfloor)\le E$. The equality and nonnegative-budget theorems leave only $sL<E<(s+1)(L-s)$. WIDE_FREE implies
$$
      L>(s-22)s(s-1)>(Q-23)(Q-2)^2.                           \tag{2}
$$
Thus
$$
 \begin{array}{c|c}
 Q>a/80 & X>150\\
 Q>a/20 & X>.94Q^3/a-1>11000\\
 Q>3a/20 & X>.0031a^2\ge310000.
 \end{array}                                                  \tag{3}
$$
For the first line use $Q>125$ and $(125-23)(125-2)^2/10000-1>150$, with the bound increasing at $Q=a/80$ as $a$ grows. For the second use $Q>500$.

Use $S=\sum J_i$, $H=\dim S$, $m=\dim J_i>0$, $Z=S^\perp$, $p_Z=E-H$, $g=\dim(Z\cap K_i)=p_Z-w$, $m+w+j=L$, $w>0$, $j\ge0$ as in the contact flag. For the pure second arms $U_i$ write $M=\dim(S\cap U_i)$, $z=B-M$. In both support types,
$$
 (c-w)H\le rm-\nu-\sigma\le cQm,\qquad M\ge m-A,\qquad z\le w .
$$
The full-support refinement is allowed since $c-w\ge D+1>1$. In particular, with $\xi=(E+1)/N$,
$$
 H\le(1+\eta)Qm,\qquad p_Z\ge (1-\eta)Qw,\qquad
 \eta=\frac{\xi}{1-2\xi} ,
 \tag{4}
$$
whenever $\xi<1/2$. Indeed $c/L>1/\xi-1$, and subtracting the bound $H\le cQm/(c-w)$ from $QL$ loses at most $Qwm/(c-w)$ from $Q(w+j)$. By (3), $\eta$ can be replaced by $.018,.06,.22$ respectively on
$$
    1<Q\le a/80,\qquad a/80<Q\le a/20,\qquad
    a/20<Q\le 3a/20.
$$

## 2. Contact bounds by variable tests

### 2.1. Small ratios

If $1.05\le Q<30$, (1) gives $X>6.2$. The $280$ generic plane tests of GRAPH_QUOTIENTS are available since $281\lceil E/b\rceil\le281\cdot35<a$ and $280<r$. Their Schubert bound is $280 M g\le H p_Z$. Using (4),
$$
 \frac M m\le\frac{1.018} {280}\frac{Q}{1-1/(.982Q)}<.13 .
$$
For the last inequality the function is convex on this interval and both endpoints suffice. Hence $m<1.15a$.

If $1<Q<1.05$, then $X>96$ by (1), $p\le E<c$, $p_Z=p$. Put $y=Q-1$, $\alpha=1-L/c>.998$. We use the finite proper-support inequalities of EFFECTIVE_FIRST §2.1:
$$
    H-m<ym/\alpha,\quad g=d-(H-m)+j>yw\alpha,\quad
    g/p_Z>y\alpha/(1+y\alpha).                                \tag{5}
$$
They follow by selecting $w$ complementary labels in the genuine radial identity ($r-1\ge c$ and $r-w\ge H$ here). Use the independent Kronecker batches there, of total size
$k=\lfloor(a-2)/4\rfloor\lfloor E/(E-B)\rfloor$. Indeed $b<E<2b$, $k\le ab/4<r$, and each pencil batch uses four private rows after two shared rows. Then
$$
 ky\ge\frac{a-6}{4}\frac B L\frac d{A+d}>2.46
$$
since $d\ge10$. But $kMg\le Hp_Z$ implies $ky(M/m)\alpha\le(1+y/\alpha)(1+y\alpha)<1.11$. Hence $m<2a$.

### 2.2. Variable numbers of tests in paired blocks

For $Q\ge30$ in this section put $q=\lfloor E/B\rfloor=2n+h$ with $h=2$ or $3$. The MATCHED_GRAPHS construction realizes $k$ general tests per pair and sixteen in the last block at row cost $kn+68$: replace the three isomorphisms there by $k-2$ isomorphisms on private rows, with the same eigenbasis products. The two base planes, then $k-2$ graphs with independent private rows, have the same simultaneous realization and radial independence argument. The last block has dimension $<4B$. As in that proof finite Grassmann incidence tests hold simultaneously, without imposing general position on the unknown plane. Writing $2M+\tau$ for its intersection dimension in each paired block yields
$$
 kM(z-\tau)\le(2M+\tau)(2z-\tau),\qquad
 \tau\ge\frac{(k-4)Mz}{(k-2)M+2z}\ge(1-4/k)\min(M,z).
 \tag{6}
$$
The first inequality is automatic if $\tau>z$. The paired intersections sum directly inside the plane. For $M>B/2$ the last block contributes codimension at most $2z$, giving
$$
                     p_Z\le ((1+4/k)n+2)w .                  \tag{7}
$$

Use $(k,\eta_*)=(100,.018),(25,.06),(12,.22)$ on the three intervals of (4), restricted here to $Q\ge30$. Each row cost is allowed: $kn\le kQL/(2B)$ and $L/B<1.313,1.007,1.0001$ respectively, so even with $68$ extra rows the cost is below $a$. Equation (7) contradicts $p_Z\ge(1-\eta_*)Qw$: use $n\le QL/(2B)$, $2/Q\le 2/30,2/125,2/500$ respectively. Hence $M\le B/2$.

In the first interval put $x=B/a>3.2$, $u=M/a$. If $m\ge1.15a$ then $.15\le u\le x/2$. Now $2n>QL/B-4\ge .866 Q(1+1/x)$. From (6), $H\le1.018Qm$ and $m\le M+A$ we get
$$
 .866(1+1/x)\left(u+\frac{24u(x-u)}{48u+x}\right)
          \le 1.018(1+u).
$$
This is impossible. The left minus right is concave in $u$ (write the nonlinear summand as a linear term minus a positive multiple of $u^2/(48u+x)$). At $u=x/2$ the desired reverse inequality is $.866\cdot1.48(x+1)>1.018(x+2)$. At $u=.15$ it holds at $x=3.2$ and the left increases thereafter, by differentiating $(1+1/x)(25x+3.6)/(x+7.2)$. Thus $m<1.15a$.

In the second interval, $2n>.968Q$. If $M\ge5a$ then $M/m>5/6$ and (6) gives $H>.968(1.42)(5/6)Qm>1.06Qm$. Otherwise $z/M>28$ for $M>0$ by (3), so $\tau>7M$. If $m\ge1.6a$ then $M/m>3/8$, giving $H>.968(4.5)(3/8)Qm$, also impossible. Thus $m<1.6a$.

In the third interval $2n>.992Q$. If $M\ge16a$ then $H>.992(4/3)(16/17)Qm>1.22 Qm$. Otherwise $z/M>680$ for $M>0$, so $\tau>3.9M$. If $m\ge2a$ then $M/m>1/2$, giving $H>.992(2.95)(1/2)Qm$, impossible. Thus $m<2a$.

## 3. Retaining the overlap term of the old-coefficient count: $Q\le a/20$

We first produce a nonzero tuple on $R_0$ outside labels, symmetric in those labels, with coefficient span dimension $e$. Every old coefficient vanishes on the radial pairs and is separately singular at its own old pair. Our estimates are
$$
 \begin{array}{c|c|c|c}
 Q & e/a\le T & \epsilon=(N-R_0+a)/N \text{ at most} & X\text{ exceeds}\\ \hline
 (1,1.5) &6.4& .0002 &96\\
 [1.5,10) &4.6& .0011 &17.48\\
 [10,a/80] &1.381& .0165 &3.2\\
 (a/80,a/20] &1.93& .051 &150 .
 \end{array}                                                  \tag{8}
$$

For $Q\ge1.5$ use the genuine plane selection of LINEAR_Q (section “Compress actual planes”) and EFFECTIVE_FIRST §2.3 with nullity $e_0=4m$ if $Q<10$, and $e_0=\lceil1.2m\rceil$ otherwise. In each case $e_0g>Hw$: use $g\ge((1-\eta_*)Q-1)w$ and (4). For instance $1.2(.982-.1)>1.018$, $1.2(.94-1/125)>1.06$. We have $H+e_0\le a(m+j)$ and
$\lceil(H+e_0)/a\rceil\le .085a+6<b-a$ by §2. Select that total evenly on $a$ labels in the genuine contact preimages $B_i$. Their lifts are independent modulo the selected radials: by symmetry fixing each selected label, the remaining marked second vectors are full spark after passage modulo its second projected subspace (a basis from the whole list exists), and a general chosen subspace of size $\le b-a$ has projected directions disjoint from the other selected marks modulo its own mark. Projection modulo all selected second marks and independence of the selected first marks therefore force all second velocities to vanish in any relation; independence of the selected second marks then kills all first velocities. Keep a projected basis and $e_0$ extra directions. The dimension inequality $e_0g>Hw$ gives a nonzero tensor relation with coefficients in the appropriate $Z\cap K_i$ even if projected rank is less than $H$. MOVING_RADIAL puts the outside coefficients in their actual singular spaces and selected independence makes that tuple nonzero. Its span is bounded by the scalar nullity $e_0$, and $R_0=r-a$. All choices can be made on irreducible constant-rank opens preserving outside-label symmetry.

If $Q<1.5$, (1) gives $X>96$. Equation (5) remains valid by the same argument since $E<c$, $\alpha>.998$. Write $u=H-m$. If $u=0$ then a nonzero common tangent is excluded by COMMON_TANGENT since $r>5L+11$. Otherwise $1\le u<dm/(\alpha L)$ and $g=d-u+j>.978d$ since $m<2a$. Thus
$$
       t_*=\lfloor(u+1)p/g\rfloor+1
       \le 2(1.5)m/(.998\cdot.978)+1 < 6.4a .
$$
The line selection of LONG_RADIAL and EFFECTIVE_FIRST §2.3 applies: $2t_*<b$, $r>3t_*$ and $r-t_*\ge b$. As there, STATIONARY_FOURIER and the lifts of a genuine nonzero tangent relation ($\nu+\sigma>0$) ensure a nonzero first velocity. The $t_*$ directions in a general $(u+1)$-plane are independent modulo the selected radials, $t_*g>(u+1)p$, and the movement correction supplies $R_0=r-t_*$ and $e\le t_*$. This proves all of (8), using (1), (3) and $E=QL$ for its last two columns.

For the old coefficients use the notation of LONG_RADIAL's “Sequential incidence” section: $f$ is the image dimension at a marked first factor, $z_0$ the added row-space dimension there, $q_0=f+z_0$, $k'$ the rank of an old coefficient, $M_0=\sum_{i=1}^a\min(i-1,k')$. Thus $0\le f\le e$, $0\le z_0\le a$. All old coefficients are generically nonzero by outside symmetry. In the top three rows of (8) we have $k'>.97a$ and $M_0>.499a^2$; in the last $k'>.94a$ and $M_0>.498a^2$. Indeed rank at most $ha$ costs at least $(1-h)(1-h/X)N>\epsilon N$ for the corresponding $h$. Such a nonzero form cannot survive $R_0$ generic radial evaluations by the scalar incidence count. The stated sums follow by subtracting the missing triangular tail from $a(a-1)/2$.

Retain **all** terms of the sequential incidence inequality before the last relaxation in LONG_RADIAL (3). It reads
$$
 M_0(b-2q_0)\le (N-R_0) f+(N-R_0+a)z_0+
                           af(e-f)-az_0q_0 .
$$
The last negative term follows exactly from $q_0(b-q_0)+fz_0+ef=bq_0+f(e-f)-z_0q_0$. It is important when $b$ is only a few times $a$. With $v=f/a$, $h=z_0/a$, and $2M_0\le a^2$, this gives
$$
 \frac{M_0}{a^2} X\le \epsilon(T+1)X+
        v(1+T-v)+h(1-v-h)
        \le \epsilon(T+1)X+\frac{(1+T)^2}{4}.                  \tag{9}
$$
For $v\ge1$ the $h$ term is nonpositive. For $0\le v\le1$ replace it by $(1-v)^2/4$; the resulting expression increases to $T$ since $T\ge1$. Every row of (8) violates (9). For example in the third row $(.499-.0165\cdot2.381)3.2>2.381^2/4$, and in the second $(.499-.0011\cdot5.6)17.48>5.6^2/4$. This rules out all $Q\le a/20$.

## 4. Two-node saturation for $Q>3a/20$

Use the genuine first-slice rank $z_1$ of a general conormal $T$ at the marked first factors, distinct from $z$ in §1. Since $w$ is the rank of the evaluations of the third support on the pair tangents, its pure second part already has rank $z_1$, so $m\le L-z_1$. We show
$$
 m<15a,\qquad m<6a\quad\text{if }c<1.1b.                    \tag{10}
$$

Use precisely the finite specialization and saturated factors of LINEAR_NODAL §§1–2, with $s=1$ and
$$
       J=\lfloor r/(2c)\rfloor,\qquad N_1=a+J-1<1.5a .
$$
Its dimension condition $2J\le N_1+1$ holds. The polynomial product $M(t)=U(t)V(t)$ has normal rank $k>0$, $u=b-k$, column and row degree bounds $d_i,N_1-d_i$ respectively, and $e=\sum_i d_i$. We have
$$
 k-z_1\le N_1 k/r<3,\qquad
 e/k\ge r/b-1,\qquad e/k\ge r/b-u/k .
$$
Both factors have degree allowances at least $\lfloor r/c\rfloor\ge2J$ for every column and row. In particular all $2J$ node evaluations are free before imposing the sample equations.

Here is the needed finite incidence argument. The ambient coefficient dimension is
$k(ac+Jc+b)-(c-b)e$. At each pair of nodes the two products coincide. Since $U$ is full at the nodes, if that common rank is $k-l$, the two $V$ ranks cost $2l(c-k+l)$ and equating the products costs $(k-l)(b+c-k+l)$. For the latter, multiplication onto the rank stratum is surjective with equal-dimensional fibers by left and right changes of bases. The sum is $k(b+c-k)+l(c-b)+l^2\ge k(b+c-k)$. These costs add across pairs.

For fixed factors, the sample kernel constraints on the independent $y_i,z_i$ cost at least $2k(r-N_1)$, by the normal minor's bound on the total sample rank loss. This counts the joint incidence, not a repeat deduction in a factor space already restricted by the samples. Finally the polynomial basis gauge costs at least $k^2$: order the $d_i$, use invertible $P$ with $\deg P_{ij}\le d_j-d_i$ (negative bound means zero), and act by $(UP,P^{-1}V)$. The diagonal blocks of equal degrees are invertible constant blocks; triangular inversion preserves the bounds. The dimension $\sum_{ij}(d_j-d_i+1)_+$ is at least $k^2$ by opposite pairs, and the action is free since $U$ is full over the rational function field. These transformations preserve all product tests and the coefficient degree bounds. A nonzero product gives at least the further scalar dimension over general samples. Thus for some stratum
$$
        (J-1)u< ac-2r-(c-b)e/k+2N_1
        \le (a-2)r/b+(c-b)(r/b-e/k)+2N_1 .
$$
The second inequality is the exact critical-rank identity with $-\sigma/b$ dropped.

Now $J\ge Q/2-1$, $Q>1500$, $c/b\le a/Q-L/b<7$. First use $r/b-e/k\le1$:
$$
             u/b< (a^2/b+6+3a/b)/(Q/2-2)<.01
$$
by (3). Then use $r/b-e/k\le u/k$. Since
$J-1-(c-b)/k>Q/2-2-6/.99>.494Q$, this gives
$u<(a^2+3a)/(.494Q)$. Hence $m\le L-z_1<a+u+3<15a$. If $c<1.1b$, (3) and $Q>ab/(L+c)-1/L$ give $Q>.47a$, so $m<6a$. This proves (10) without an unspecified asymptotic threshold.

## 5. Conditional outer-code discard, $Q>a/20$ and $D\ge3L/a$

Combine §2.2 for $Q\le3a/20$ with §4 above that line. We have $m<15a$ and $m\le B-\lceil E/B\rceil+2$ by (3), so EXACT_CONTACT_FLAG §3 gives
$$
                   H\le (Q+w/D)m\le(Q+a/3)m .
$$
If $c\ge1.1b$, then $D>.099b$, $Q>500$, so more precisely $H\le1.021Qm$. Set $\rho=8m$ in this case. If $c<1.1b$ then $Q>.47a$, $m<6a$, $H\le1.71Qm$, and set $\rho=12m$.

In both cases $H+\rho\le a(m+j)$ and $\lceil(H+\rho)/a\rceil\le 13a+1<b-a$. Apply GOLDEN_RATIO §1: the independent selection of §3 now uses all $\rho$ scalar relations together. It yields an outside full-spark code $\alpha_i$ of dimension $\rho$ on $N_0=r-a>.49ab$ labels, for which
$$
    \frac{\dim\sum_{\rm outside}\alpha_i\otimes U_i}{\rho E}
    \le \frac{(H+\rho)w+\rho H}{\rho E}
    \le\frac{H}{\rho Q}+\frac1Q+\frac H E <.15 .             \tag{11}
$$
Indeed the first term is at most $\max(1.021/8,1.71/12)$, and $H/E<1.71(15/11000)$ by (3). This argument applies to all supports and does not assume random code coefficients.

Here is a finite lower bound contradicting (11). In the isotropic column specialization of OUTER_CODE, each column has dimension $q_l$ equal to the floor or ceiling of $E/b$. Thus $q_l\ge500$, $q_l\ge .049a$ and $q_l\le a$. The outside code is normalized before degeneration; in the limit, any set of a fraction $\lambda$ of the vectors has span at least $\lambda\rho$ by the trace estimate. Set $q'=q_l$ and write $d_l$ for the product rank in this column. Suppose $d_l<.15q'\rho$. Use the large-component test of OUTER_CODE §2 with first projection dimension at least $3q'/4$. Its proof by transcendence degrees bounds the number of exceptional labels, including owners and the product basis, by
$$
          a+d_l+\frac{d_l\rho}{q'/4-1}
       \le a+.15q'\rho + .605\rho^2 .
$$
The use of the **assumed small tested rank** instead of its universal bound matters in this count. The displayed quantity is less than $.08N_0$: when $Q\le3a/20$ use $\rho\le16a$, $X>11000$; otherwise use $\rho\le120a$, $X>310000$. Thus the code spans added by large components sum to dimension at least $.92\rho$.

If a large component has first projection dimension $h\ge3q'/4$, each monomial group in the germ proof of OUTER_CODE §3 has size at most $\rho\le120a\le\binom{h+3}3$ since $h\ge .036a$ and $a\ge10000$. Its degree-three normalized lex gain is at least $(h+4)/4$ as in EFFECTIVE_FIRST §3.3. Projecting successively modulo the previous code spans therefore gives
$$
           d_l\ge .92\rho\cdot 3q'/16>.15 q'\rho ,
$$
a contradiction. This proves the lower bound $.15 q_l\rho$ in every column. Direct summation, $\sum_l q_l=E$ and the compact degeneration argument of OUTER_CODE §1 contradict (11).

## 6. The remaining near-diagonal sector: four classes and a short Hall radius

We now have $Q>a/20$ and $1\le D<3L/a$. By (3),
$Q>ab/(L+c)-1/L>.499a$ and $b>.11a^3$. Thus $b\ge2500(a+D)$. If $D<100$, then $(aD-1)(2a-4+D)<2b$ and NEAR_DIAGONAL applies. Assume $D\ge100$.

Use SECTOR §§1–3, including its actual collision, simultaneous path realization and private-column pooling. We give a new integer allocation under these smaller width gates. Here $m_0=\lfloor r/a\rfloor$, $D_0=2m_0-b$, $h=r-am_0$. Thus $m_0\ge1249(a+D)$, and $D/2\ge D_0\ge32$, since
$$
               bD/(2L+D)-2<D_0<bD/(2L+D)+2/a
$$
and $D_0$ is integral. On the directed cycle with full receivers $i\to i+1$, write $M_i=m_0+u_i$ for owner sizes, $K_i=b-M_i$, $d_i=M_i+M_{i+1}-b$, and $\ell_g=c-M_g-M_{g-1}$.

**Offsets.** First suppose $0\le h\le a/2$. Take
$$
       n=\lfloor a/5-h/4\rfloor,\qquad v=\lfloor a/14\rfloor,
$$
and use $n$ isolated minus ones, $n+h$ ones in $v$ nonempty runs, and $a-2n-h$ zeros. On the circle separate every consecutive pair of the $n+v$ nonzero runs by a positive string of zeros. This is feasible since $n+h\ge v$ and $a-3n-h-v>0$. The class $j=u_i+u_{i+1}$ has counts
$$
       2n,\quad a-3n-h-v,\quad 2v,\quad n+h-v
$$
for $j=-1,0,1,2$, respectively. Each is at least $a/9$ by the displayed floors and $a\ge10000$. For $h>a/2$ build the offsets at $a-h$ instead, then replace each by $1-u_i$. This gives the required sum $h$ and classes $0,1,2,3$, again of size at least $a/9$. In particular $-1\le u_i\le2$ and $|M_i-r/a|\le2$.

Thus $M_i\ge K_g$ for all $i,g$, $1\le d_i\le D_0+3$, and $d_i+2\le\ell_g\le a+D$ by $2D_0\le D$ and $a\ge10000$. Put
$$
 x_g=K_g\ell_g-(r-M_g-M_{g-1}),\qquad
 X_g=x_g+\sigma\mathbf 1_{\{g=0\}},\qquad
 T=\sum_g X_g=\sum_i M_i d_i .
$$
The equality is the cycle identity in SECTOR §4. Its demand estimate still gives
$(D_0-6)m_0\le X_g\le (D_0+12)m_0$.
Indeed the equal-mean term is $\mu(2\mu-b)-\sigma/a$ with $\mu=r/a$, between $D_0m_0-\sigma/a$ and $D_0m_0+2m_0+D_0+2$. Its change has absolute value at most $2(a+D+2)+4(m_0+1)$ by the displayed expansion there. Use $\sigma<L+c\le5m_0$ and $m_0\ge1249(a+D)$.

**Round by residue.** Write $N_j$ for the total labels in class $j$. The fractional counts $q^*_{jg}=N_j X_g/T$ lie in $[.07m_0,1.45m_0]$ since $a(m_0-1)/9\le N_j\le a(m_0+2)$ and
$a(m_0-1)(D_0-1)\le T\le a(m_0+2)(D_0+3)$. Round the two classes other than $0,1$ to floors or ceilings preserving their integer row sums. For the remaining demands $W_g$ take the largest integer $q_{1g}\le q^*_{1g}$ congruent to $W_g\bmod D_0$. Its row shortfall is a nonnegative multiple of $D_0$ less than $aD_0$, by $\sum_gW_g=D_0N_0+(D_0+1)N_1$ (here $N_0,N_1$ count labels in the two classes). Restore it in units of $D_0$ on distinct columns. The equations
$D_0q_{0g}+(D_0+1)q_{1g}=W_g$
give integral counts with the correct sums. The changes in $q_{1g}$ and $q_{0g}$ are at most $D_0$ and $D_0+1+2(D_0+3)/D_0$, respectively. Therefore
$$
                 .06m_0\le q_{jg}\le1.5m_0 .                  \tag{12}
$$

**Integral transportation.** Fix a class with $n'$ donors. Arrange target intervals of lengths $q_{jg}$ consecutively on a circle of circumference $N_j$. Place provisional donor starts equally spaced by $N_j/n'\in[m_0-1,m_0+2]$. Match donors to starts so that each is at distance $>2m_0$ from both forbidden intervals (its own and its full receiver). Each donor forbids fewer than $20$ starts by the interval upper bound and spacing. Each start forbids fewer than $140$ donors: its $2m_0$-neighborhood meets at most $4/.06+2$ target intervals by (12), each excluding at most two donors. Both are less than $n'/2$ since $n'\ge a/9$. Hall therefore gives a perfect matching. In that order use the actual consecutive donor intervals of lengths $M_i$; their starts move at most $3n'\le3a$. Allow every edge where the two intervals have circular distance at most $m_0/2$. All allowed edges avoid forbidden intervals since $3a+m_0+2+m_0/2<2m_0$.

The donor and target degrees are at most $36$ and $5$, by bounding the neighborhoods of lengths $2m_0+2$ and $2.5m_0$ with (12) and the minimum donor length. Put a lower bound $p_0=3(a+D)\le .0025m_0$ on **every** allowed edge. Residual margins are nonnegative. For any nonempty set of donors let $U$ be its interval union and $V$ the union of the target intervals they see. With $U_t$ denoting the circular $t$-neighborhood, their original slack $S=|V|-|U|$ is at least $|U_{m_0/2}|-|U|$. Every outside donor having an edge into $V$ lies entirely in $U_{4m_0}$: add the two edge distances, one target length and one donor length. By summing the increases $\min(2t,\text{gap size})$ over the gaps we have
$|U_{4m_0}|-|U|\le8S$. Hence at most $9S/m_0$ outside donors have such an edge. The total slack lost on subtracting the lower bounds is at most
$$
                 (9S/m_0)36p_0\le .81 S .
$$
Integral bipartite flow followed by restoration of the bounds gives the required counts $p_{ig}$; this argument applies independently to every class.

Thus $\sum_g p_{ig}=M_i$, all positive groups satisfy $p_{ig}\ge3\ell_g$, and
$\sum_i d_i p_{ig}=X_g\ge x_g$. These are exactly the receiver inequalities of SECTOR §§1–3 on the actual Hamilton cycle, so its genuine tangent proof applies. No local rank is extrapolated to unrelated global assignments.

This finishes the contradiction in every case. The resulting nonzero full minor of the actual polynomial tangent matrix has integer coefficients and degree at most $2abc$. Repeated univariate interpolation on $\{0,\ldots,2abc\}$ supplies the official grid witness.

**O.** The proof by itself does not cover every $5\le a<10000$. Combined with the prior effective outer-width theorem it implies the residual enclosure $5\le a<10000,\ b<(100a)^{12}<10^{72},\ c>L$, before applying any further width reductions. No finite experiment enters the argument, and no Lean or official acceptance is asserted.
