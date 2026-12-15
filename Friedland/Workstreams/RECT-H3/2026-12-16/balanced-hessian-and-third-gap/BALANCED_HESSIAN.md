# Balanced graph blocks and compressed Hessian planes

**M+C.** Relative to the archived paper results, every strict rectangular H3 format with $a\ge142$ has the full actual critical tangent span and a bounded integer-grid witness, without a further width, aspect, gap, support or slack condition. The calculation is an exact rational interval proof, not a sample of ranks. This does not assert H3 below this threshold.

## Inputs and reductions

All paths below are under Friedland/Workstreams/RECT-H3 at e4a9da0519249347ba7059daf27d2121e06b2634. Write F1 for 2026-12-16/small-axis-and-width-free-reductions/FIRST_1000.md, F10 for 2026-12-16/inclusive-boundary-and-narrower-box/EFFECTIVE_FIRST_10000.md. Use their inputs on actual contacts and on the short, equality and nonnegative regions, and the following:
- 2026-12-16: first-gap-and-widthfree-third/PROOF.md, seven-eight-closure/{PROOF,MIXED_GROWTH,LINEAR_MIXED}.md, five-rows-and-third-width/TORUS.md, affine-fiber-and-split-global-ranks/GRAPH_QUOTIENTS.md and exact-contact-flags-and-additive-band/{MATCHED_GRAPHS,EXACT_CONTACT_FLAG}.md;
- 2026-12-15: bounded-gale-closure-and-extended-negative-routing/{FRACTIONAL_PURE_ARM,MULTICAST,SMALL_Y}.md, contact-planes-and-global-negative-peeling/NEGATIVE_BEYOND.md, all-c-coverage-and-mixed-hessian/{MIXED_HESSIAN,FREE_M}.md, linear-50-and-global-negative-packets/WIDE_FREE.md and non-equality-routing-and-bounded-obstructions/DUAL_SUBMERSION.md.

By F1 and the width theorems of seven-eight-closure we need only $142\le a\le999$, $1\le X=b/a<100$. By the remaining stated inputs take
$$
 A=a-1,\ B=b-1,\ L=A+B,\ D=c-L>0,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r>3b,\ Q=E/L.
$$
Nonnegative budgets and equality cases being removed, the canonical index $s$ satisfies
$$
 sL<E<(s+1)(L-s),\qquad s=\lfloor Q\rfloor,\qquad a\ge2s+1 .
$$
See F10 §1 and the adjacent-index bound used in NEGATIVE_BEYOND §1. Since $L<100899<38\cdot60\cdot59$, WIDE_FREE already removes $s\ge60$.

## 1. Extending the cubic width fallback

In fact at $c>L$ the WIDE_FREE conclusion $L\le(s-22)s(s-1)$ suffices from $s=30$. We detail the quantitative changes, keeping the actual templates, incidence arguments and notation in the cited papers. Let $W=s(s-1), Y=E-sL,\ \kappa=W+Y$. For $Y<W$ and $L\le2\kappa$, NEGATIVE_BEYOND applies as stated: $J=L-Y>W>Y$ gives $q=1,R=Y$ in that paper, $J-R\le2W$. Otherwise, throughout the remaining regimes $L>2W$ and $b>W$.

For $20\le Y<W$, use MULTICAST with one exception per cluster, $K=L/20+1$. Its actual packing, odd increments and pairing need only $L>2\kappa$, $W\ge870$, and more than ten clusters (here $c>L$). The forbidden-degree sum is at most $0.4L+19<c$. For $1\le Y<20$, use the concentration and chain assignment of SMALL_Y. Here $v/c<(Y+1)/L<.012$ and the fraction of active owners is at most $Y/\kappa+v/c<.035$. With $d_j$ the remainders there, each full cluster of budget $L$ has $d_j<L/3$ since $L>2\kappa$. In the last cluster of budget $b_v$ one has $d_v\le b_v/3+2\kappa/3$, since $d_v\le\min(b_v,\kappa)$. Thus $\sum d_j<c(Y+1)/3$. The chain length bound $\sum d_j/\rho+v$ is below $.346c$ for odd $Y$ ($\rho=Y+1$), below $.512c$ for even $Y$ ($\rho=Y\ge2$). The odd case has at least $.965c/2$ short templates; in the even case at most $.006c$ are short, leaving ample full templates and untouched inactive lists. Each remaining ordinary list has its original bound $W+19$ and every cluster is touched by at most four ordinary templates. The endpoint matching and source Hall estimates therefore apply with $K=L/W+1\le L/20+1$.

For both smaller-$Y$ arguments the fixed second-label bound is $s+1+v_i+5\le6s+6<b/4$, using $b>W$ and $s\ge30$. For the exterior count $N$ in MULTICAST, $r-N\le(2L/20+7)s+4$, $2aK\le.2ab+2a$. As $r>ab/2,\ ab/L\ge a/2\ge s+1/2,\ 2a\le L+2$, these imply $N-2aK>2L$ and $N>4a$. Also $f(2s)-E=sL-4s^2+2s-Y>(s-6)L>L+K+2$. These are precisely the needed exterior and fixed-space inequalities in MULTICAST §§3–5 with $m=1$. No several-exception hypothesis on the residual of the partial owner is needed.

For $Y\ge W$, $L>2s^2$. Use WIDE_FREE with $M_0=s-20$, $K=M_0L/Y+1$; the gate follows from $Y^2+2WY\le M_0LW$. The number of clusters is $>Y/(2M_0)>10$, and $8K+2Y/W+9<L/2$ since $K\le L/(s-1)+1$. The fixed-label counts for $m_0\le M_0$ exceptions are
$$
 r-N\le(2K+Y/W+4)s+m_0+3<2L,\qquad
 s+m_0+v_i+5\le6s-15+Y/(s-1)<5s-17+L/(s-1)<b/4.
$$
For the first bound, dividing by $L$ gives at most $(2s-39)/(s-1)+7/(s+1)<2$; for the second use $Y<L-s(s+1)$ and $L>2s^2$. The argument of FREE_M applies with $2v_i\le P_i$ since $10s\le W$. The homogeneous capacity is at least $21(3b/4)>r-N$; the support argument in WIDE_FREE uses $(m_0-1)(s+1-m_0)\ge2s$ for $4\le m_0\le s-20$, still true by the endpoints. For the exterior estimate put $\gamma=2M_0/Y+2/L\le2s/W+1/s^2<.071$. On $2s+1\le a\le W$, $aW/(a+W)-\gamma a$ is increasing, and at $2s+1$ exceeds $2s-11$, since $(2s+1)^2/(2s+1+W)<5$ and $\gamma(2s+1)<7$. For $a>W$, $(1/2-\gamma)a>2s$ suffices. Hence $ab/L-\gamma a>s+m_0+4$ just as required there; the $f(2s)-E$ estimate is unchanged. This verifies the width fallback using actual tangent columns in each branch.

## 2. Two quantitative contact bounds

Use the hypotheses of F1 §1 on a hypothetical generic defect, in characteristic zero. In particular
$$
 S=\sum J_i,\ H=\dim S,\ m=\dim J_i>0,\ p_Z=E-H,\ g=p_Z-w>0,\ m+w+j=L,\ w>0,\ j\ge0,
$$
and $n_1,n_2$ are the two projection ranks of the contact $m$-plane. Both support types are included since $c-w>1$. Write $y=m/L,\ K=\lceil E/B\rceil,\ \eta\ge L/D$. For $(E+1)/(ab)\le\xi<1/2$ we may use $\eta=\xi/(1-2\xi)$ by the exact floor formula. The replay maintains
$$
 H\le C Qm,\qquad p_Z\ge p Q(L-m),\qquad
 C=1+\eta(1/Q+(1-1/Q)(K-2)/B),\qquad
 p=\frac{1-\eta/Q}{1+\eta(K-2)/L}.
$$
Larger $C$ and smaller positive $p$ are allowed; one can also use $C=1+\eta$ by F10. Indeed the loss $\delta$ of EXACT_CONTACT_FLAG §3 satisfies $\delta\le K-2$ and $\delta/m\le (K-2)/B$ using $n_2\le\min(B,m)$. Since $g=E-L-H+m+j\le E-L$ (the tangent intersection has dimension $m+j\le H$), the first flag inequality gives $C$. The second, with $r-E\ge QD$, gives
$$
 (D+j+\delta)p_Z\ge (QD-m)(L-m)+Q(L-m)j .
$$
Here $rj\ge Q(D+L)j$ absorbs the extra term, and the contribution $\delta w$ can be discarded. Dividing proves the bound on $p$. Once $m\le B-K+2$, $\delta=0$ and one can use $C=1+\eta/Q,\ p=1-\eta y/Q$. In particular
$$
                         g\ge(pQ-1)(L-m).
$$

## 3. Balanced genuine graph blocks

Let $U_i$ be the pure second arm of dimension $B$, and $M=\dim(S\cap U_i)$ (constant by symmetry), so $n_1\ge m-M$, $M\ge m-A$. Divide $E$ into $d=\lceil E/(2B)\rceil$ nearly equal integral parts $u_i$ (floor and ceiling). Set $k=\lfloor a/d\rfloor$. We use this test only for $k\ge2,\ B<u_i\le2B$. In each part we can realize $k$ general test $B$-planes with $k$ rows, simultaneously on the actual rank-one quotient.

Indeed write that block as $W_0\oplus U\oplus V$ of dimensions $2B-u_i,u_i-B,u_i-B$. The first two row maps kill a common mark $y_0$ and identify a fixed complement with $W_0\oplus U$ and $W_0\oplus V$, respectively. Besides the marks their joint kernel is generated by the products of the row difference with the common $W_0$ basis. A general additional test plane is the graph of $T:W_0\oplus U\to V$. Use one private row mapping the complement by $T$ into $V$, killing $y_0$. Under the second row identification, the endomorphism with image in $V$ is diagonalizable for general $T$ (the square restriction to the last summand has distinct nonzero eigenvalues). For every eigenvector, the private row minus the eigenvalue times the second row gives a kernel product. The first row plus the private row at $y_0$ gives the test mark, its arm the desired graph. All these products are independent by the private coordinates and the initial two-row description, and exhaust the kernel. Unused rows are killed by products. This gives a genuine specialization on a radial basis; the closed intersection tests transfer as in GRAPH_QUOTIENTS. In particular no genericity of the unknown contact planes is imposed.

For each block choose an $h_i$-plane containing its intersection with $S$, with $\sum h_i=H$ (enlarge the intersections as necessary). The Grassmann incidence with the $k$ independent generic tests requires
$$
 kM(u_i-B-h_i+M)\le h_i(u_i-h_i).
$$
This is automatic if the bracket is negative; otherwise use the usual codimension of intersection dimension at least $M$. Put $x_0=M/B$, $\beta=k/2$, $1<\tau\le\min_i u_i/B$. After division by $u_i^2$ we may lower $kB/u_i$ to $\beta$ and $u_i/B$ to $\tau$ (negative final brackets require no comparison). Average with weights $u_i/E$ and use concavity on the right. With $v=H/E$ we get
$$
              \beta x_0\big(1-(1-x_0)/\tau-v\big)\le v(1-v).      \tag{B}
$$
Two consequences are used.

* Put $\gamma=L/B$. If $\beta(p-\gamma/\tau)>p$, then $x_0\le c_0=p/[\beta(p-\gamma/\tau)]$. Otherwise, under the contrary assumption $x_0>c_0$, one has $\beta x_0>1$, and the difference of the left and right of (B) is decreasing in $v\in[0,1]$. Substitute $v\le1-p(1-y)$ and $1-x_0\le\gamma(1-y)$; division by $1-y$ gives the contradiction. Thus $m\le A+B c_0$ and $y\le1-(1-c_0)/\gamma$.
* Suppose $y\le Y_0$ and $T_0=\min(Y_0,1/C)$. A proposed upper bound $b_*$ for $M/m$ is valid if with $u=b_*\gamma$,
$$
 \beta u\ge1,\quad \beta u(1-1/\tau)>C,\quad
 \beta u[1-1/\tau+(u/\tau-C)T_0]>C(1-CT_0).
$$
Indeed the latter two tests give the strict inequality throughout $[0,T_0]$ by affinity, and increasing $u$ preserves it since the bracket is then positive. If $Y_0\ge1/C$ the last test implies $u>C$, which already suffices when $y>1/C$ since $x_0\le1$. Otherwise for the actual $u'=x_0/y$ substitute $v\le Cy$ into (B), divide by $y$, and contradict this strict inequality if $u'\ge u$. To justify the substitution, the difference is decreasing in $v$: it has derivative $-1-\beta u'y+2v$, which need not be negative from $\beta u'\ge1$ alone. The test at zero gives the stronger $\beta u'>C$, hence $-1-\beta u'y+2v<-1+Cy\le0$.

Apply the projection estimate also after exchanging axes. Independently the fractional pure-arm lemma (5) gives $n_1/m\ge1-C/[(1-2/a)\gamma]$ and the exchanged version with $\gamma=L/A$ (weakening $1-2/b$ to $1-2/a$). The replay uses the stronger available lower bound on each projection. In its function blocks, for $\ell\le E/B\le u$, $d_0=\lceil\ell/2\rceil$, the lower bound on $\tau$ is $\ell/d_0$ or the minimum with $2d_0/(d_0+1)$ if $d$ may increase, minus $1/B$ for rounding; this follows from the increasing sequence $2j/(j+1)$. Bounds in the reverse orientation are identical.

## 4. Compressed Hessian incidence

For any $1\le h_1\le m$ take a general $h_1$-plane in $J_i$. Let $n_i'=\min(n_i,h_1)$ (here the subscript denotes projection axis), and
$$
 T'=n_1'n_2'-\binom{n_1'+n_2'-h_1}{2}.
$$
Whenever DUAL_SUBMERSION (3) holds at sizes $A,B$ on $r-1$ old pairs, with $1\le e\le r-1$ and $e\le T'-H+m+j$, one has
$$
                              eg\le h_1(L-m).
$$
Indeed the product dimension calculation and annihilation of F1 §2 apply to the smaller plane, since the Hessian vanishes on the entire $J_i$. If the intersection of this product space with the old radial span has dimension $l$, then $d'-T'+l\ge g$ for $d'=E-L$, exactly as there. Generic full spark of an $e$-plane of relations follows likewise by the permutation symmetry of the family enlarged by a Grassmann bundle of $h_1$-planes. The chosen plane costs $h_1(L-h_1)$ instead of $m(L-m)$; the fibre above the generic old pair tuple gains $h_1(m-h_1)$ by varying the plane in this same $J_i$, besides $e(l-e)$ for the coefficient choices. These are actual distinct incidence points since the small plane is recorded. On the common rank stratum the submersion count of F1 therefore gives $e(d'-T'+l)\le h_1(L-m)$ as claimed.

Write $G>0$ for a lower bound on $pQ-1$, $H/m\le h$, and $\lambda_i\le n_i/m$ for the nonnegative projection bounds. For any $h_1$ such that $e=\lfloor h_1/G\rfloor+1$ meets the submersion gate, the preceding conclusion is impossible. Thus necessarily
$$
             T'\le H-m-j+\lfloor h_1/G\rfloor\le(h-1+1/G)m .
$$
For the full plane $T'\ge Tm^2$ with $\lambda=\min(1/2,\lambda_1,\lambda_2)$ and
$$
 T=\begin{cases}\lambda(1-\lambda),&\lambda_1+\lambda_2<1,\\
 \lambda_1\lambda_2-(\lambda_1+\lambda_2-1)^2/2,&\text{otherwise}.\end{cases}
$$
This is the monotone continuous lower bound of F1 §2. For a smaller plane $T'\ge h_1\min(\lambda m,h_1)/2$: when $\lambda m/h_1\le1/2$ use the first case, and on $1/2\le t=\lambda m/h_1\le1$ use $t^2-(2t-1)^2/2\ge t/2$ by concavity. For $t\ge1$ both projections are full.

Suppose $m/a\le M_0$, and submersion holds for all integers $e\le D_* a$. If $M_0/G+1/a\le D_*$, the full plane can be used. Otherwise put $h_1=\lfloor(D_*a-1)G\rfloor$, so $h_1/a\ge h_*=(D_*-1/a)G-1/a$. When $h_*>0$ and
$$
 h_*\min(\lambda/2,h_* /(2M_0))>(h-1+1/G)/a,
$$
all $m\ge h_1$ are impossible by compression and the full plane is valid below $h_1$. Either way if $T>0$ update $M_0$ by the upper bound $(h-1+1/G)/(aT)$. The replay repeats only such justified tightenings, not a fixed-point assertion.

## 5. Exact interval comparisons and the two final exclusions

In the replay, local variables a,A denote the lower and upper endpoints $a_-,a_+$ of the actual first axis. Also $x\le X\le z$. The script uses
$$
 L_-=1+x-2/a_-,\quad L_+=1+z-2/a_+,\quad
 Q_0=\max\{s,3/(1+(1-2/a_+)/x)\}<Q<q=s+1-\frac{s(s+1)}{a_+L_+}.
$$
Indeed $L_-\le L/a\le L_+$ and $E>3b$. The first arm bound uses $1+(1-1/a_-)/z\le L/B\le1+1/x$; in reverse, $1+x\le L/A\le1+z+(z-1)/(a_--1)$. Set $K_*=\lceil q(1+1/x)\rceil$. The test for zero loss $M_0<x-(K_*-1)/a_-$ is stronger than $m\le B-K+2$.

For the old tuples of sizes $A,B$ on $r-1$ marks or $a,b$ on $r-t_0$ marks with $t_0\le a$, the count $R_0$ satisfies
$$
 R_0/(ab)\ge r_*=1-q(1+1/x)/a_- -1/(a_-x).
$$
Choose $0<t<1$ with $t(1+(1-t)/x)<r_*$. The minimum-rank number of DUAL_SUBMERSION then exceeds $ta$ in both applications. Thus the replay can use
$$
 D_*=\frac{2t(r_*-1/(a_-x))}{1+r_*}.
$$
Indeed for $1\le e\le D_* a<a$, divide the gate by $a(ab+R_0)$ and use that $(R_0/(ab)-1/(a_-x))/(1+R_0/(ab))$ increases with $R_0$. The old count exceeds $a$. The script chooses $t$ by an integer square root and checks its inequality exactly.

**Submersion exit.** Set $e_0=\lfloor (h/G)m\rfloor+1$. Then $e_0g>Hw$ and $t_0=\lceil(H+e_0)/m\rceil\le h+h/G+2$. If the replay certifies $e_0\le D_*a$, $t_0\le a$ and $m\le b-t_0$, the genuine selected-count variation of F1 §1 produces a nonzero annihilator of the auxiliary differential with full-spark coefficients on $r-t_0$ old labels. This contradicts submersion.

**Mixed exit.** Take $\rho=\lceil(a-h)m\rceil$, so $H+\rho\le am$ by integrality. When $h<a$ and $M_0\le x-1$, TORUS §1.1 applies, with $N_0=r-a$, $P_*=(H+\rho)w$. We have the bounds
$$
 N_0/a^2\ge n_0=r_*x,\quad \rho/a^2\le\rho_0=(1-h/a_+)M_0+1/a_-^2,\quad
 H/b\le H_0=hM_0/x,\quad
 P_* /(b\rho)\le U_*=(1+1/x)/(1-h/a_-).
$$
Check $n_0\ge2\rho_0$. Use MIXED_GROWTH (M) with $2\le n\le12$, $q_0=\lfloor\max(3,Q_0(1+(1-2/a_-)/z))\rfloor\le\lfloor E/b\rfloor$, $g_0=\min(n,\lfloor a_-/q_0\rfloor)$ blocks, $t_i=t'=\min(\lfloor a_-/g_0\rfloor,q_0)$, and positive multiplicities $n_i$ as equal as possible with sum $n$. Put
$$
 B_*=\prod_i\binom{t'+n_i-1}{n_i},\quad
 T_0=(1-nH_0/t')\min(B_*/a_+^2,n_0),\quad
 A_0=n(1+K_* H_0/a_-)/a_-,\quad
 \pi_0=1-\frac{n(n-1)}{2a_-x}.
$$
As in LINEAR_MIXED §3 the actual column sizes are at most $K_*$, so the moving cost divided by $a^2$ is at most $A_0$. The successful test for some $0<\epsilon<1$ is
$$
 \epsilon T_0>A_0,\quad\pi_0>0,\quad
 \rho_0\left(\frac{U_*}{1-A_0/(\epsilon T_0)}\right)^n
              <(1-\epsilon)\pi_0T_0 .
$$
Indeed take $d_*^n=(1-\epsilon)\pi_0 T_0/\rho_0$ in (M). Since the true distinct-column probability $\pi\ge\pi_0$, the denominator of the cost there is at least $\epsilon\pi T_0a^2$, giving a strict contradiction. There is no independence assumption on the unknown coefficients or moving quotient.

**C.** Run python3 balanced_hessian.py with assertions enabled. The recursion splits only integer first-axis intervals or real aspect intervals, always covering the parent. It verifies 646 leaves: 39 empty, 169 covered by §1, 403 by submersion and 35 by mixed growth. These are boxes, not tensor formats. No random test is used.

The generic defect is thus impossible. A full minor of the actual tangent matrix is a nonzero integer polynomial of degree at most $2abc$, so successive univariate interpolation gives the official grid witness. **O:** This proof alone does not dispose of smaller first axes. No Lean or official-verifier acceptance is claimed.
