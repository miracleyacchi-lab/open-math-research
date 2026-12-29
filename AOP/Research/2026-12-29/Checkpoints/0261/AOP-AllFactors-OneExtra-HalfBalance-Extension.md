# One-extra terminal numerical extension to h <= L/(2c)

Status: proposed corollary-level strengthening of independently accepted ArbitraryAxis-OneExtra-FullRemainders-PartialGrassmann-Induction. It uses the earlier accepted mixed binary full-sign theorem in its h<=L/4 range (verify exact source), reduced-slack arbitrary-axis upper/lower theorem, stronger far-upper theorem, and already audited codim-one truncation/partial Grassmann proof. No new genericity claim. Independent audit requested.

Claim same actual grouped + one-shared all-q mixed rank as prior theorem with parameters M-gamma=t(L+c)+q+1,t>=e2,q>=0,gamma>=0, but enlarged
L>=4c²+4c, h<=L/(2c), M>=(L+c)^4.
Base c2 h<=L/4 exactly the mixed binary range. All smaller-axis states inherit new h bound since c'<=c and same Y, L,M,t. Actual subset ranks therefore by same induction. q>=L easy singleton grouping lower as before (BC tangent independence and simple lines), q0 immediate.

For strict upper cq<L:
- if q>=h, reduced-slack upper theorem applies since h<=L/4 (c>=2), h<=q+c-3, and max_{2<=k<=c-1} k(q+c-k)<=L: if q>=c-3 maximum (c-1)(q+1)<=L as previously, else <=2c²<=L.
- if q<h, stronger upper theorem requires max_{2<=k<=c}[k(q+c-k)+k-1]<=L. Bound by c(q+c)+c <= L/2+c²+c <=L (L>=4c²+4c). Its h<=L/4 condition holds. So all actual far-upper q handled unchanged.
Perfect cq=L: h<=q/2 (instead of old q/4) still satisfies every unified theorem actual condition h<=L/4, h<=q+c-3, q>=c-3, (c-1)(q+1)<=L (q>=4c+4), and base-free restricted W_y because h<=(c-2)q for c>=3. No need q/4 in that proof.

Lower cq>L: choose d=ceil(L/q) as in prior accepted proof. If d<c, same actual same-sign split and smaller d theorem (new h inherited), perturb axis coefficients nonzero. If minimal d=c>=3, (c-1)q<L<=c q, so q>=L/c>=4c+4, h<=q/2, and L>=4c²+4c. If L>=(c-1)(q+1), unified lower theorem applies with actual h<=q+c-3, h<=L/4, all exact max conditions. Its restricted W_y avoids base because h<=(c-2)q. If L<(c-1)(q+1), use the identical actual codim-one truncation argument §§3-5 of prior full-remainders theorem: true smaller-axis rank at q'=q+1 from induction, all proper subcollections surj, generic quotient lines fill cokernel and actual joint reduced row Grassmann dominance. Reduced q0=q-1: h<=q/2 <=q0+c-3 for c>=3,q>=2; q0>=c-3, (c-1)(q0+1)<L, c q0>=L by same old arithmetic, and h<=L/4. The restricted W_y dimension/base-free condition follows from h<=(c-2) q0 (c>=3,q0>=q/2). Uniform polar, collision/birational and nonrational fibre graph comparison exactly unchanged. Hence actual full rank of reduced maps implies original actual rank L as before. No hidden h<=q/4 condition remains in lower image proof; it was a sufficient bound used in previous statement.

Thus this is a genuine numerical strengthening of the same all-c one-extra terminal to h<=L/(2c), conditional only on confirming base mixed binary theorem h<=L/4 and prior audited exact proof chain. Does not change its required M,t,L gates or assert arbitrary multiple extras.


## Base source exact readback

Git repository miracleyacchi-lab/open-math-research, ref 93a4b910be1a2208d60d86eb32bb9aaafac870fa, AOP/Research/2026-12-29/PROOFS/MIXED_BINARY_COMMON_DIRECTION_TERMINAL.md §1 states h<=L/4, M>=(L+2)^4, t_*=floor((M-gamma)/(L+2))>=e2 for arbitrary gamma>=0; gamma<=M/2 is explicitly only a simpler sufficient bound replacing the t_* gate. Our c2 true grouped parameter t>=e2 gives t_*>=t. For q range 0<=q<=L, t=t_* because remainder q+1<=L+1<D=L+2, and §§2-4 of that exact accepted binary source prove actual grouped+shared tangent ranks (q=L endpoint explicit). If q>=L use easy singleton lower grouping as in prior one-extra induction. Thus no gamma<=M/2 restriction is introduced at half-balance or elsewhere.
