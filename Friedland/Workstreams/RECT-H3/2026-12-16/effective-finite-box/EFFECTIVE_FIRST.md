# An explicit first-axis cutoff

**M.** Every strict rectangular H3 format with
$$
                                  a\ge 10^8
$$
has full actual critical tangent rank and the required integer-grid witness. No parity, aspect, third-axis gap, Gale-rank or ratio-layer assumption is added. The large constants below are sufficient, not optimized. The proof uses only finite inequalities from the cited papers; in particular we do **not** appeal to an unspecified threshold in the earlier asymptotic results.

All references are under Friedland/Workstreams/RECT-H3 at 8e0fa2ac59601279f1dd0fa57d80c92d19d3a66e. In the 2026-12-16 directory use:

- complete-short-axis-and-unbounded-ratio-three/PROOF.md and the archived diagonal and $d\le9$ theorems;
- affine-fiber-and-split-global-ranks/{GRAPH_QUOTIENTS,CONTACT_FLAG,STATIONARY_FOURIER}.md;
- exact-contact-flags-and-additive-band/{MATCHED_GRAPHS,EXACT_CONTACT_FLAG,ADDITIVE_BAND,GOLDEN_RATIO,OUTER_CODE}.md for their finite constructions, dimension inequalities and specialization arguments;
- all-large-first-axes/PROOF.md §1 and its companion papers, **only** the explicit sector $a\ge200000,\ b\ge100000(a+c-L)$.

The 2026-12-15 inputs are quadratic-aspect-and-primitive-negative-path/QUADRATIC_ASPECT.md, linear-50-and-global-negative-packets/{WIDE_FREE,LONG_RADIAL}.md, all-canonical-positive-budgets/PROOF.md, all-equality-layers/PROOF.md, all-equality-and-negative-transfer/CONTACT_SHADOW.md, first-layer-half-square-and-cut-lattices/MOVING_RADIAL.md, full-support-plane-compression-and-actual-periods/LINEAR_Q.md, diagonal-threshold-and-larger-defect-free-band/COMMON_TANGENT.md, and the standard contact identities in uniform-high-rank-contact/{LIFTS,PROOF}.md.

## 1. Reduction and notation

Let $A=a-1,\ B=b-1,\ L=A+B,\ N=ab,\ r=R,\ E=N-r,\ Q=E/L,\ d=E-L,\ D=c-L$. Suppose a generic defect. We may take $c>L$, $d\ge10$, and
$$
                    X=b/a>350
$$
since $700\cdot350^2<10^8$ and $3120\cdot350<10^8$ in QUADRATIC_ASPECT. Thus $L/b<1.003$, $L/B<1.003$, $r>N/2$, $1<Q<a/2$.

Use the genuine spaces of CONTACT_FLAG: $S=\sum J_i$ of dimension $H$, $Z=S^\perp$ of dimension $p_Z=E-H$, $g=\dim Z_i=p_Z-w$, $m=\dim J_i>0$, $m+w+j=L$, $w>0$, $\nu>0$, $\sigma=rL-cE\ge0$. We have in either support
$$
 (c-w)H\le rm-\nu-\sigma\le cQm,\qquad
 M=\dim(S\cap U_i)\ge m-A,\quad z=B-M\le w
$$
for the pure second arms $U_i$ of dimension $B$. For $k$ arbitrary generic $B$-planes realizable as tests as in GRAPH_QUOTIENTS, the Schubert inequality gives
$$
                         k M g\le H p_Z                         \tag{1}
$$
because $p_Z-B+M\ge g$. This also applies at full support since the actual intersection description with $Z$ is valid there ($c-w\ge c-L+1>1$). The genericity is required of the test planes in their **specialized** model only, not of the unknown auxiliary contact plane. We retain the genuine paired-block dimension counts of MATCHED_GRAPHS for the other layouts.

## 2. Ratios $1<Q\le a/1000$

As $(E+1)/N<.001004$, the exact floor $E=\lfloor NL/(L+c)\rfloor$ yields $c/L>N/(E+1)-1>990$. Thus
$$
                 H\le1.002 Qm,\qquad p_Z\ge .998 Qw .          \tag{2}
$$
For the latter subtract $H\le cQm/(c-w)$ from $QL$ and use $m/(c-w)<1/989$.

### 2.1. Ratios below $300$, contacts $m>3a$

Here $M>2m/3$. If $Q\ge1.05$, then $g/p_Z\ge1-1/(.998Q)>.045$. By GRAPH_QUOTIENTS, §1, $k=20000$ generic tests are allowed: the row cost is $\lceil E/b\rceil(1+k)\le301\cdot20001<a$, and $k<r$. This contradicts (1), since $20000(2/3)(.045)>1.002\cdot300$.

For $1<Q<1.05$ put $y=Q-1=d/L$, $\alpha=1-L/c>.998$. Here $p\le E<c,\ p_Z=p$. In this proper-support case we use
$$
       H-m<ym/\alpha,\qquad g>y w\alpha,\qquad
       g/p_Z>y\alpha/(1+y\alpha).                            \tag{3}
$$
For completeness, the contact identities give $\dim\sum P_i\otimes J_i=rm-\nu-\sigma-(c-p)H$. The sum has dimension at least $gH+wm$: take $w$ labels whose $F_i=Tz_i$ span a $w$-space complementary to each outside $P_j$. Such a choice follows by label symmetry since the other $z_i$ span the third axis ($r-1\ge c$), so some $w$ are independent modulo $P_j$. The outside $J_j$ span $S$ by symmetry and $r-w\ge H$; projecting modulo that $w$-space yields $gH$ dimensions and its kernel contains the $wm$ selected directions. Consequently $(c-w)(H-m)<cym$, and $g=d-(H-m)+j\ge d-(H-m)>y w\alpha$ follows by $m\le L-w$.

Use the Kronecker batches in GRAPH_QUOTIENTS §1, now with $\lfloor(a-2)/4\rfloor$ independent batches, each of size $t=\lfloor E/(E-B)\rfloor$. Their proof uses two base rows in common and four fresh private rows per batch; independent generic postcompositions of the pencils allow all the blocks to be prescribed as general tuples together. The tests are independent by the private-row projections, and all can be extended to a radial basis by the same argument. We have $0<E-b<b$, and $k=\lfloor(a-2)/4\rfloor t<r$ since $t\le b$ and $r>N/2$. Since $t\ge B/(A+d)$,
$$
      k y\ge\frac{a-6}{4}\frac B L\frac d{A+d}>2.48
$$
by $d\ge10$, $a\ge10^8$ and $L/B<1.003$. But (1) and (3) give $ky(M/m)\alpha\le(1+y/\alpha)(1+y\alpha)<1.11$, a contradiction.

### 2.2. Ratios $300\le Q\le a/1000$, contacts $m>20a$

Use the block construction in MATCHED_GRAPHS §1. With $q=\lfloor E/B\rfloor$, $q=2n+h$, $h\in\{2,3\}$, its row cost is $5n+68\le 2.5(1.003)Q+68<a$. Each pair forces an intersection dimension at least $2M+\min(M,z)/5$, and for $M>B/2$ the last block has codimension at most $2z$ in the stated sense of that proof. If $M\le B/2$, then
$$
 H\ge2.2 n M\ge1.1(Q-4)(.95m)>1.002 Qm.
$$
If $M>B/2$, then
$$
 p_Z\le(1.8n+2)z\le(.9q+.2)w<.998Qw.
$$
Each contradicts (2).

### 2.3. All remaining contacts in §2

We give one numerical old-coefficient contradiction for the three selections below. In each case a nonzero old tuple of forms vanishing radially on the outside data, singular at their own outside labels, is obtained on an irreducible constant-rank family with permutation symmetry of the outside labels. Write $R_0$ for the number of outside labels and $e$ for the span dimension of their coefficients. The bounds will be
$$
                       R_0\ge r-13a,\qquad e\le22a .           \tag{4}
$$

For $Q\ge1.5$ select $a$ labels and use nullity $e_0=4m$ for $Q<300$, and $e_0=\lceil1.1m\rceil$ for $Q\ge300$. Thus $e_0\le22a$, and $e_0 g>Hw$ by (2) and $g\ge(.998Q-1)w$. The actual plane-selection proof of LINEAR_Q and MATCHED_GRAPHS §2 applies: indeed $H+e_0\le a(m+j)$, and the evenly spread local size is at most
$$
          \lceil (1.002 Qm+22a)/a\rceil\le .02004a+23<b-a
$$
since $m\le20a$. The lifts of the selected directions in the actual $B_i$ are independent modulo the selected radials. Retain a basis modulo all radials and $e_0$ more directions. With projected rank $h'\le H$, the condition $e_0g>h'w$ gives a nonzero tensor relation in the quotient with coefficients in the appropriate $Z_i$: the domain has dimension $(h'+e_0)g>h'(g+w)$. MOVING_RADIAL places the outside coefficients in their singular spaces, and selected independence makes the outside tuple nonzero. Its coefficient span has dimension at most the scalar nullity $e_0$. All choices can be made generically while preserving outside symmetry, so (4) holds.

If $Q<1.5$, we have $m\le3a$, proper support, and (3) remains valid by the same proof. Write $u=H-m$. If $u=0$, there is a nonzero common tangent, excluded by COMMON_TANGENT since $r>5L+11$. Otherwise $u\ge1$ and $g=d-u+j>.99d$, since $u<1.002dm/L$ and $1.002(3/350)<.01$. Then
$$
      t_*=\lfloor (u+1)p/g\rfloor+1
         \le 2(1.002)(1.5)m/.99+1\le 13a .
$$
The long selection of LONG_RADIAL applies with this count: $2t_*<b$, $r>3t_*$, $r-t_*\ge b$. The first contact projection is nonzero by STATIONARY_FOURIER and the actual contact lift of a nonzero projective tangent relation (whose kernel dimension is $\nu+\sigma>0$). Thus the selected lines obtained by intersecting the $J_i$ with a general $(u+1)$-plane are independent modulo the selected radials as in that proof. The inequality $t_*g>(u+1)p$ and MOVING_RADIAL give a nonzero old tuple with $e\le t_*$, proving (4) also here.

Now $N-R_0+a\le E+14a<.0011N$. Each old coefficient has rank $k'>.99a$: forms of rank $\le .99a$ have codimension at least $(a-.99a)(b-.99a)> .009N$ in the matrix space and cannot survive $R_0$ generic radial evaluations by the elementary scalar-incidence argument. In LONG_RADIAL (3), $q_{\rm old}\le e+a\le23a$, and $M_{\rm old}=\sum_{i=1}^a\min(i-1,k')>.49a^2$. Its left side is at least
$$
              .49a^2(b-46a)>.425a^2 b .
$$
Its right side is at most
$$
         .0011N(23a)+a(22a)^2/4<.372a^2 b
$$
by $b>350a$. This contradiction finishes §2.

## 3. Ratios $Q>a/1000$: the actual width is much larger

Let $t$ be the canonical index $f(t)\le E<f(t+1)$, $f(t)=t(L-t+1)$, on the increasing branch; equality and the endpoint are already covered. Then $t\ge\lfloor Q\rfloor>a/1000-1$. Positive budgets are covered, so $tL<E<(t+1)(L-t)$. By WIDE_FREE, valid since $t\ge60$, the remaining formats must have
$$
       L>(t-22)t(t-1)>.99(a/1000)^3,\qquad b>9\cdot10^6 a .
$$
Here $a/1000\ge10^5$ and $a^2/10^9\ge10^7$. In particular $L/B<1.000001$.

The explicit near-diagonal sector applies if $D<50a$ or $QD<350L$. In the first case $100000(a+D)<5.1\cdot10^6 a<b$. In the second, $D/L<350000/a\le .0035$ and hence
$$
       Q\ge \frac{ab/L}{2+D/L}-1/L>.499a.
$$
Thus $D<900L/a$ and $100000(a+D)<b$ using the displayed bounds on $a,b$. Both cases have $a\ge200000$. We may therefore take
$$
                  D\ge50a,\qquad QD\ge350L .                    \tag{5}
$$

### 3.1. Exact contact upper bounds

Put $K=\lceil E/B\rceil\le a$, $n_1=\dim\pi_1J_i\le a-1$. By the finite identities in EXACT_CONTACT_FLAG and ADDITIVE_BAND, if $m\le B-K+2$ we have
$$
 H\le Qm(1+w/(QD)),\qquad p_Z\ge Qw(1-m/(QD)).
$$
Otherwise
$$
 H\le Qm(1+w/(QD)+Ln_1/(mD)),\qquad
 p_Z\ge Qw(1-(n_1+m/Q)/D).
$$
In the second case $m>b-a$ so $L/m<1.000001$. In either case (5) yields
$$
                    H\le1.023 Qm,\qquad p_Z\ge .977 Qw.         \tag{6}
$$

### 3.2. Contacts $m>50a$

Use the ADDITIVE_BAND layout: $q=\lfloor E/B\rfloor$, $n_*=\lfloor q/4\rfloor$ pairs, $q-2n_*-2$ single blocks, and a final block of dimension $2B+(E-qB)$ with sixteen tests. The row cost $q+3n_*+51\le 1.75(1.000001)a/2+51<a$ is valid. Since $M>.98m$, the actual simultaneous incidence counts give, if $M\le B/2$,
$$
        H\ge(q-2+n_*/5)M\ge(1.05Q-3.25)(.98m)>1.023 Qm
$$
using $Q>10^5$. For $M>B/2$ they give
$$
      p_Z\le(q-n_*/5)z\le(.95q+.2)w<.977 Qw .
$$
Both contradict (6).

### 3.3. Contacts $m\le50a$

Put $\rho=12m\le600a$. We have $H+\rho\le a(m+j)$ by (6), and the local size when distributed evenly over $a$ labels is at most $26a+601<b-a$. By the genuine scalar selection and moving-radial argument in GOLDEN_RATIO §1 we obtain an outside full-spark configuration $\alpha_i$ on $N_0=r-a$ labels with
$$
 \frac{\dim\sum_{\rm outside}\alpha_i\otimes U_i}{\rho E}
       \le\frac{(H+\rho)w+\rho H}{\rho E}
       \le\frac{1.023}{12}+\frac1Q+\frac{1.023m}{L}<.086 .       \tag{7}
$$

We spell out the numerical version of OUTER_CODE, using **degree three** rather than degree two for its lex shadow. In its isotropic degeneration, each column has dimension $q_l\in\{\lfloor E/b\rfloor,\lceil E/b\rceil\}$, thus $q_l\ge a/1000-1$, $q_l\le a$. For that column let $d_l\le q_l\rho$ be the tested product rank. The number of discarded indices (owners, product basis and small-component exceptions) is at most
$$
 a+d_l+\frac{d_l\rho}{q_l/2-1}
     \le a+600 a^2+2.001(600a)^2<.73\cdot10^6a^2 .
$$
This is less than $.2N_0$, since $N_0=r-a> .49ab>4.41\cdot10^6 a^2$. The code span from large components therefore has dimension at least $.8\rho$ by the isotropic trace bound. The specialization and parameter-count argument is unchanged; it permits the code to depend on the original marks.

If a large component has first projection dimension $h\ge q_l/2$, then every group of monomials in the proof there has size at most $\rho\le600a\le\binom{h+3}{3}$, since $h\ge a/2001$ and $a\ge10^8$. The lex and weighted shadow estimate of CONTACT_SHADOW in $h+1$ variables with degree three therefore gives a factor at least $(h+4)/4\ge q_l/8$. Indeed one may homogenize initially to any sufficiently large degree; the initial lex segment of this size is obtained from degree three by a common power of the first variable. This is the only change to that argument. Summing the gains in each projected code span yields
$$
                   d_l\ge(.8\rho)q_l/8 .
$$
The column contributions are direct and $\sum_l q_l=E$, so the left side of (7) is at least $.1$, the final contradiction.

This proves full genuine tangent rank. The nonzero $abc$-square minor of the literal polynomial tangent map has integral coefficients and total degree at most $2abc$. Repeated univariate interpolation on the coordinate grid $\{0,\ldots,2abc\}$ gives the official H3 integer witness. No finite experiment substitutes for any of these rank implications.

**O.** This first-axis bound by itself does not treat every $a<10^8$.
