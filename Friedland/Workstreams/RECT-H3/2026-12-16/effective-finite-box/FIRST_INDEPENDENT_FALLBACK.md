# A fully effective large-first-axis fallback

**M.** Every strict rectangular format with $a\ge10^{26}$ and $c>L=a+b-2$ has full critical tangent span and the prescribed H3 integer-grid witness. This is a conservative explicit bound, not a feasible exhaustive-search threshold.

All manuscript names refer to Friedland/Workstreams/RECT-H3. Use 2026-12-16/all-large-first-axes (the explicit sector only), 2026-12-16/exact-contact-flags-and-additive-band/{ADDITIVE_BAND,EXACT_CONTACT_FLAG,MATCHED_GRAPHS,OUTER_CODE}.md, 2026-12-16/affine-fiber-and-split-global-ranks/{CONTACT_FLAG,GRAPH_QUOTIENTS,STATIONARY_FOURIER}.md and the following 2026-12-15 inputs: QUADRATIC_ASPECT.md, AXIS_SUM.md and the small $E-L$ layers, COMMON_TANGENT.md, LONG_RADIAL.md, LINEAR_Q.md and MOVING_RADIAL.md. In the asymptotic manuscripts only the displayed finite rank, incidence and construction arguments are invoked. We supply the numerical inequalities here.

## 1. Reduction and contacts

Let $r=R,\ E=ab-r,\ Q=E/L,\ d=E-L,\ A=a-1,\ B=b-1,\ D=c-L$. Suppose a defect. We have $r>ab/2$ and $E=\lfloor abL/(2L+D)\rfloor\ge L$ by strict precriticality. Take $d\ge20$, by AXIS_SUM and the small-$d$ closures (at $d=0$ the own annihilator is zero). QUADRATIC_ASPECT gives $b/a>10^{11}$: otherwise $a\ge\max(700(b/a)^2,3120b/a)$. The explicit sector gives $b<100000(a+D)$, so $D>10^{-6}b>200a$. Further,
$$
 \frac{QD}{L}\ge\frac{ab}{L}\frac{D}{2L+D}-\frac D{L^2}
              >10^{-7}a-1>200
$$
since $L/b<1+10^{-10}$ and $D<ab$.

Use the genuine generic-defect spaces $P,p,s_P,w,J_i,m,j,S,H,Z,p_Z=E-H$ of CONTACT_FLAG and its cited lifts. Write $U_i$ for the pure second arm, $M=\dim(S\cap U_i)$ and $z=B-M$. As in MATCHED_GRAPHS, $M\ge m-A$, $z\le w$, $m+w+j=L$, $m,w>0$ at both supports. We have
$$
                   H\le1.021 Qm,\qquad p_Z\ge .990 Qw .       \tag{1}
$$
Indeed use the finite substitutions in ADDITIVE_BAND. The exact projection loss vanishes when $m\le B-\lceil E/B\rceil+2$. Then the relative errors are bounded by $w/(QD),m/(QD)\le .005$. Otherwise $m\ge b-a\ge L/3$, and the original flag incurs at most the additional upper error $L(a-1)/(mD)\le .015$ and lower error $(a-1)/D\le .005$.

When $Q<200$, the floor inequality gives $c/L>ab/(E+1)-1>10^{20}$ and $E<c$. Hence $p<c,\ p=p_Z$ and, with $\alpha=1-L/c>.99$, $Y=Q-1$ and $u=H-m$,
$$
     u< Ym/\alpha,\quad s_P=d-u+j>Yw\alpha,\quad
     p=w+s_P,\quad s_P/p\ge Y\alpha/(1+Y).                  \tag{2}
$$
These are the finite proper-support movement identities of GRAPH_QUOTIENTS §3. For example $(c-w)u+\nu+\sigma\le(r-c)m$ and $r-c=cY+\sigma/L$ give the first bound; using $m\le L-w$ in $u<cYm/(c-w)$ gives the second. No lower absolute contact-size assumption enters (2).

## 2. Large contacts $m>100a$

Then $M>.99m$. For $Q\ge200$ use the ADDITIVE_BAND matched layout with $q=\lfloor E/B\rfloor$, $n=\lfloor q/4\rfloor$. The independent radial realization costs at most $q+3n+51<a$ first rows since $q\le(1+10^{-10})Q$ and $Q\le a/2$. It gives $n$ pairs, $q-2n-2$ singletons and the final block of size $2B+(E-qB)$ with sixteen tests. For $M\le B/2$ the incidence estimates there yield
$$
  H\ge(q-2+n/5)M\ge(1.05Q-3.25)M>1.021 Qm
$$
by $q\ge Q-1$ and $Q\ge200$. For $M>B/2$ the final-block codimension is at most $2z$, so
$$
  p_Z\le(q-n/5)z\le(.95q+.2)w<.990Qw.
$$
Both contradict (1).

For $1.05\le Q<200$ take $k=10000$ generic $B$-planes by GRAPH_QUOTIENTS §1, since $\lceil E/b\rceil(1+k)\le201(1+k)<a$. Their Schubert test $kMs_P\le pH$ contradicts (2): its left side divided by $pm$ exceeds $10000\cdot .99^2(.05/1.05)>400$, whereas $H/m\le1+Y/\alpha<203$.

For $1<Q<1.05$ put $h=E-B=d+A$, $t=\lfloor E/h\rfloor$. Use $J=\lfloor a/8\rfloor$ independent Kronecker batches of GRAPH_QUOTIENTS §1 instead of two. This is the identical simultaneous radial construction: the two base rows are shared and each pencil has its own four private rows and independent target automorphism. Thus $2+4J\le a$; its $k=Jt$ test radials are independent by private-row projection within and across batches. Also $k\le (a/8)E/h< b<r$ and $h/E<.06$, so $t\ge.9E/h$. Consequently
$$
       kY\ge\frac a9\frac{.9 E}h\frac dL
                 \ge\frac{a d}{10(d+a-1)}>1.9
$$
by $d\ge20$. Thus $kMs_P/(pm)>.99^2(1.9/1.05)>1.7$ whereas $H/m<1.06$. This finishes large contacts.

## 3. Small contacts, $m\le100a$, $Q<200$

Here $u$ cannot vanish: it would give the same nonzero $J_i=S$ in every projected tangent, prohibited by COMMON_TANGENT since $r>5L+11$. By (2), $s_P\ge d-u>.99d$ since $m/L<10^{-8}$. Set
$$
          t=\lfloor (u+1)p/s_P\rfloor+1
               \le 2Qm/.99^2+1<41000a .
$$
The first projection of $J_i$ is nonzero by the actual tangent lifts, symmetry and STATIONARY_FOURIER. Use the general $(u+1)$-plane selection in $S$ from LONG_RADIAL, meeting the $J_i$ in lines with nonzero first velocities. Here $2t<b,\ r>3t,\ r-t>b$, so the chosen $t$ lifts are independent modulo their selected radials by its long-selection proof. Since $t s_P>(u+1)p$, the kernel on these selected lines with coefficients in $P_i$ is nonzero. MOVING_RADIAL gives a nonzero old tuple with coefficients in the corresponding $P_i$, span dimension $e\le t$. The rank and permutation hypotheses of LONG_RADIAL (3) hold by the same generic kernel construction. In particular every nonzero old form has matrix rank $k'>.99a$: the old $r-t$ generic radials give the usual incidence bound, and $(a-.99a)(b-.99a)>E+t$.

In the notation of that inequality write $q'=f+z'\le e+a\le41001a$, $M'=\sum_{i=1}^a\min(i-1,k')>.49a^2$. We would have
$$
 M'(b-2q')\le(E+t+a)q'+a e^2/4
          \le 201b\cdot41001a+a(41000a)^2/4 .
$$
The left is greater than $.48a^2 b$ while the right is below $.01a^2 b$ because $b/a>10^{11}$ and $a\ge10^{26}$. This is impossible.

## 4. Small contacts, $m\le100a$, $Q\ge200$

Put $\rho=10m\le1000a$. As in ADDITIVE_BAND, select $a$ labels and distribute $H+\rho$ directions equally to within one in their actual $B_i$ planes of dimension $m+j$. This is allowed by (1) and $Q\le a/2$; the individual counts are at most $100a<b-a$. The LINEAR_Q selection and MOVING_RADIAL give the same genuine full-spark code $\alpha_i$ on $N=r-a$ outside labels as in ADDITIVE_BAND, with
$$
      \dim\sum_{i\ {\rm outside}}\alpha_i\otimes U_i
                    \le(H+\rho)w+\rho H<.11\rho E .           \tag{3}
$$
Indeed the right side divided by $\rho E$ is at most $1.021/10+1/Q+1.021m/L<.11$.

For the opposite estimate use OUTER_CODE §§1–3 with $x=\lfloor(E-b)/(a-1)\rfloor$ empty columns, distributing the $r$ radial marks on the others at loads at most $a-1$, possible since $r\le(a-1)(b-x)$. The same isotropic normalization and specialization argument applies. Count only the empty columns. At each such column the first vectors have full ambient dimension $a$ and there are no omitted owners. Use the large components of first projection dimension at least $a/2$ as in that proof. The number of exceptional or basis indices is at most
$$
     a\rho+\frac{a\rho^2}{a/2-1}
               \le a\rho+3\rho^2<4\cdot10^6 a^2 <.01N,
$$
by $N>.49ab$. Thus the contributing code directions span at least $.99\rho$. The normalized degree-two lex estimate in OUTER_CODE §3 applies because $\rho\le1000a<\binom{\lfloor a/2\rfloor+2}2$. It supplies at least $.99\rho a/6$ dimensions per empty column, with no asymptotic error. Since $xa/E\ge (E-b-a)/E>.99$ for $Q\ge200$, summing gives more than $.16\rho E$. This contradicts (3), completing the proof.

The absence of generic defects gives a nonzero full minor of the literal critical tangent matrix, of degree at most $2abc$. Univariate interpolation in each entry yields the integer-grid witness. With the already established short and diagonal branches, this is an effective large-$a$ bound for all strict formats.
