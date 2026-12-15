# Complete first layer through b < 1.1 a²: high-evaluation second jets

**M.** Fix \(0<\varepsilon<.1\). For all sufficiently large \(a\) depending on \(\varepsilon\), every strict rectangular H3 format with \(0<E-L<L\), \(a\le b\le(1.1-\varepsilon)a^2\), has full ordinary critical tangent rank and the original integer-grid witness. In particular this includes \(b/a^2\) and \(d/a^2\) both tending to one, without a square-boundary margin. This does not assert unrestricted \(b\) or bounded \(a\).

Use \(\beta=b/a^2,\tau=d/a^2\), \(N=ab,A=a-1,B=b-1\), \(L=A+B\), \(Y=d/L\), \(Q=1+Y\), \(r=R\). The preceding actual Farey manuscript ([G61 Farey proof](https://github.com/miracleyacchi-lab/open-math-research/blob/478de28905779e9ce320965f23dfab3474190183/Friedland/Workstreams/RECT-H3/2026-12-15/multi-shared-descent-and-quadratic-short-axis/FAREY_FIRST_LAYER.md), §§4–7) handles \(\beta<.99\), uniformly for large \(a\). For \(.99\le\beta\le1.1-\varepsilon\), its §4 covers \(0<\tau\le.65\) by a fixed positive margin, since \(\tau(2-1/(1+\tau/\beta))<.91\) throughout. Its §7 covers \(.65\le\tau\le.87\), since \(\tau(1-\tau)\ge.1131>.11\ge\beta(\beta-1)\). The two upper \(E\) levels \(E=2L-2=f(2)\), and \(E=2L-1\), are respectively the previously proved equality and positive-budget cases. Therefore assume \(.87\le\tau\le1.1+O(1/a)\), \(E\le2L-3\).

Suppose a generic defect. For large \(a\), \(c>E\) follows from the floor formula and \(Q<2\), so \(p<c\). Use the prior notation \(u=H-m\), \(s=d-u+j\), \(w=p-s\), \(H=E-p\). One has \(m>0\), \(w>0\) and the exact movement inequalities
\[
 u<C_wYm,\quad C_w=\frac{c}{c-w}=1+O(1/a),\qquad
 s>Yw/(c/(c-L)),\quad w\le L-m.
\]
In particular \(H<(2+O(1/a))m\). All O-constants below are absolute except those involving a fixed margin depending on \(\varepsilon\).

## 1. The decisive high evaluation ranks come from two genuinely marked pairs

For any distinct labels \(i,j\), \(K_i\cap K_j=0\). Indeed a form singular at both actual pairs is a form on the \((a-2)\)-by-\((b-2)\) quotient obtained by killing both first and both second marks. The other \(r-2\) projected actual pairs are generic there and span, since
\[
 (a-2)(b-2)-(r-2)=E-2L+2\le0.
\]
This uses actual projected pair genericity, conditional on the two marked pairs, and the elementary generic rank-one span result. Now the kernel of first evaluation \(G\mapsto G^t x_j\) on \(P_i=P\cap K_i\) maps injectively by \(G\mapsto G y_j\) into the annihilator of \(x_i,x_j\), since the second kernel equals \(P_i\cap K_j\subset K_i\cap K_j\). Thus first evaluation rank is at least \(s-a+2\) at every old first mark. This permits frames much larger than those obtained by counting first-kernel witnesses in an arbitrary space.

Put \(n_2=\dim\pi_2 J_i\). We have \(n_2\ge (1-3/a)m\) for large \(a\). In fact choose \(a\) labels whose generic second marks are independent. Their full pure first-factor arms before radial quotient sum to \(A_{\rm amb}\otimes\langle y_1,\ldots,y_a\rangle\), of dimension \(a^2\). The \(r-a\) other generic radial images are independent in the quotient of dimension \(a(b-a)\), since \(E\ge a(a-1)\) in this range. Therefore only the \(a\) selected own radial lines disappear from that pure-arm sum. The \(a\) pure first pieces of the \(J_i\)'s thus sum directly inside \(S=\sum J_i\), giving \(a(m-n_2)\le H<(2+O(1/a))m\).

## 2. Exact transpose frame incidence and single-component shadow

Let \(X_2=\pi_2 J_i\) in the own second quotient. If all \(G\in P_i\) restrict to rank \(\le k\) on \(X_2\), put \(e=s-a+2>0\) when \(s>a-2\). A general \(e\)-plane \(U\subset P_i\) has injective first evaluation at every old mark, by §1 and intersection of its Grassmann opens. Then necessarily
\[
 e(A-k)(n_2-k)\ \le\ e(d-e)+n_2(B-n_2).                   \tag{1}
\]
Indeed in the \((A,B)\) own quotient, choose \(X_2\) in dimension \(n_2(B-n_2)\). For fixed \(X_2\), each arbitrary basis form imposes the usual determinantal codimension \((A-k)(n_2-k)\) on restriction, so \(e\) basis forms impose \(e\) times this number. This count is an upper bound for the all-combinations restriction locus; that locus is invariant under change of basis, so passing to the \(e\)-plane subtracts \(e^2\). For fixed \(U\), on the injective-first-evaluation open, each of the \(R_0=r-1=AB-d\) projected generic old second marks costs \(e\) dimensions, since it annihilates the rank-\(e\) evaluated space. The old first marks are otherwise free. Dominance over the original generic old pairs gives (1). No independent generic model for \(K_i\) is used.

If some actual \(G\in P_i\) restricts to rank \(h_2\) on \(X_2\), it gives \(h_2\) independent first jets in a single normalized moving frame component on the smooth fixed-\(T\) fiber. This is the same local computation as AGGREGATE_SHADOW, transposed: the evaluation \(G y_i\) is zero for \(G\in P_i\); differentiation gives \(\dot G y_i=-G\dot y_i\). Thus evaluating modulo \(P_i\) measures a first-jet image of rank at least \(h_2\). Take \(G\) as the first center form in the normalized \(s\)-frame; constant normalizing functionals give the \(s\) constant vectors in the vector-valued germ count. Quotient radials successively by the preceding label spans and use only the first frame component's \(h_2\) independent leading linear variables. For any integer \(z\) with \(\binom{h_2+z}{z}\ge N\), the pinned lex-shadow argument in that component, and the exact radial dimension and upper bound, give
\[
                        \frac{h_2 r}{z+1}\le wH.            \tag{2}
\]
This is precisely the one-component form of the same proof: each label's baseline \(sN_i\) leading terms remains, and the first component adds at least \(h_2 N_i/(z+1)\); sum \(N_i=r+H\), compare to \(rs+pH\). Full first jet rank in other components is not needed. The uniform \(h_2\) and choice of a frame containing its witness can be made label by label on generic opens.

## 3. Small and medium contacts need no first-axis projection

If \(m<20\) and \(u=0\), use COMMON_TANGENT (\(r>5L+11\)). If \(u>0\), the short selection length \(t=\lfloor (u+1)p/s\rfloor+1<60<a\) for large \(a\), using \(u<1.01m\), \(s>d-21\), \(p\le E\) and \(E/d\le1+1.1/.87+o(1)\). Apply EXACT_RADIAL_KERNEL (10)–(11). The short selected lines proof allows either velocity to be nonzero, so no positive first projection is assumed. The auxiliary submersion inequality in (10) holds for \(t<60\) since \(r-t>.99 N\) and the generic rank floor \(K>.9a\) (a rank \(\le .9a\) locus has dimension less than \(.92N\)); the left side is order \(aN\), the right side \(O(N)\). This contradicts \(ts>(u+1)p\).

Choose \(\delta_0=\min(\varepsilon/5,.001)\) and \(\mu=1/(10\beta)-\delta_0\); in particular \(.089<\mu<.102\). Suppose \(20\le m\le\mu b\). Then \(e=s-a+2\ge d-1.01m-a>(.75+o(1))a^2\), and \(B/e<1.5\) for large \(a\). The right side of (1) divided by \(e\) is at most
\[
 d-e+n_2(B-n_2)/e\le a+1.01m+1.5m\le a+3m.
\]
For \(20\le m\le a\), taking \(k=\lfloor .5\min(A,n_2)\rfloor\) would give \((A-k)(n_2-k)\ge A n_2/4>.24 a m\), larger than \(a+3m\). Thus an actual form has \(h_2\ge.49m\), in particular \(h_2\ge10\) integrally. Set \(z=\lceil a^{1/3}\rceil\); \(\binom{h_2+z}{z}\ge z^{10}/10!>N\) eventually, and (2) contradicts \(H<(2+O(1/a))m\), since \(r/L=\Theta(a)\) and \(a/(z+1)\to\infty\). For \(a\le m\le\mu b\), taking \(k=\lfloor(1-\delta_0)a\rfloor\) would give \((A-k)(n_2-k)\ge\delta_0^2 a m/4>a+3m\) for large \(a\). Thus \(h_2>(1-\delta_0)a\). Set \(z=4\), so \(\binom{h_2+4}{4}>N\) eventually. The left of (2) exceeds \([(.2-.2\delta_0)+o(1)]a^2 b\), whereas
\[
 wH\le L(2+O(1/a))\mu b
     \le [(.2-2\beta\delta_0)+o(1)]a^2 b .
\]
Since \(\beta\ge .99\), this is a strict contradiction.

## 4. Large contacts recover a fixed first-axis projection by retaining actual w

Now \(m>\mu b\). The movement bound with the actual \(w\), rather than replacing it by \(L\), implies \(H/m\le1+C_wY\). After multiplying the first-projection estimate by \(b/a\), the normalized baseline is \(1+O(a^{-1})\) as before, and the normalized movement loss is at most
\[
 \frac ba(C_w-1)\frac dL \frac BE
       \le \tau\,\frac wL+O(a^{-1})
       \le (1-\mu)\tau+O(a^{-1}).
\]
For the first inequality use \(c>N/(E/L+1/L)-L\), so \(C_w-1\le (Q L+1)w/[N L-(Q L+1)(L+w)]\); cancel \(Q L\) against \(E\) and use \(B/L\le1\). For the second use \(w\le L-m\), \(L/b=1+O(a^{-1})\). This normalization is independent of \(\varepsilon\).

Apply the actual pure-first-projection estimates and Farey gates from the predecessor manuscript. For \(\Delta=E-2B\le0\) with proper Farey endpoints, the normalized rounding loss is at most \(\beta(\beta-\tau)/(\beta+\tau)+O(a^{-1})\). For exact Farey points it is zero. At upper Farey endpoint \(1\), §5 of the predecessor manuscript gives \(O(a^{-1})\) rounding loss because \(2B-E=O(a)\). For \(\Delta>0\), §4 similarly gives \(O(a^{-1})\) (since \(\Delta<2A\)). In the latter endpoint or upper-wedge cases \(\tau=\beta+O(a^{-1})\), so the same bound up to \(O(a^{-1})\) applies throughout. For \(.87\le\tau\le\beta\le1.1\) the function
\[
               (1-\mu)\tau+\frac{\beta(\beta-\tau)}{\beta+\tau}
\]
is increasing in \(\tau\). Its derivative is \(1-\mu-2\beta^2/(\beta+\tau)^2>0\), using \(\mu<.102,\ \beta\le1.1,\ \beta+\tau\ge1.86\). Its maximum at \(\tau=\beta\) is \(\beta-.1+\beta\delta_0\le1-\varepsilon+1.1\delta_0\). The \(O(a^{-1})\) displacement \(\tau>\beta\) causes only \(O(a^{-1})\) change. Thus \(n_1/m\ge .5\varepsilon(a/b)\) for all sufficiently large \(a\). Here \(n_1\gg_\varepsilon a\) since \(m>\mu b\).

Finish by the genuine first-side aggregate argument. Take \(s_0=\min(s,\lfloor A/3\rfloor,\lfloor B/(2A)\rfloor)\); the small-frame incidence of HIGHER_FRAMES gives rank \(>.95s_0 n_1\), since \(2d/(n_1 B)+2A/(s_0B)=o(1)\). If desired this incidence follows directly from §1 when \(s_0\le s-a+2\), but the already pinned small-frame proof applies without that extra gate. The dimension and rank checks there hold: \(r-1>.99 AB\), every own form has rank \(>.99A\) since \((A-.99A)(B-.99A)>d\). Use a fixed degree \(z=8\), since the useful components now have \(\gg_\varepsilon a\) independent variables, so their required binomial lower bound dominates \(N\). One obtains \((.45/9)s_0 n_1 r\le wH\). But \(s_0\ge.3 a w/L\) by \(s>Yw/(c/(c-L))\) and the other two cutoffs; dividing by \(wm\) contradicts \(H/m<2+O(a^{-1})\), as \(a^2r/(bL)=\Theta(a)\). Thus all contacts are excluded.

A full minor of the original ordinary tangent map gives the integer-grid witness by coordinatewise interpolation on \(0,\ldots,2abc\). Dependencies: uniform-high-rank-contact/{PROOF,LIFTS}, bounded-gale-closure-and-extended-negative-routing/EXACT_RADIAL_KERNEL, diagonal-threshold-and-larger-defect-free-band/COMMON_TANGENT, high-aspect-coefficient-one-and-zero-cut/HIGHER_FRAMES, full-first-layer-and-aggregate-frame-shadow/AGGREGATE_SHADOW, and the predecessor Farey and pure-arm manuscript §§4–7, pinned in DEPENDENCIES.md. No finite computation is used in this new theorem; the separately saved pure-arm replay C is optional. No Lean or official acceptance claim.
