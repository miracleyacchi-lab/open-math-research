# Thirty-one narrow lower endpoints by split and charged packets

**M+C.** In strict H3, for each of the 31 triples frozen in packets31.py, the actual affine tangent spaces at $R$ general rank-one points span the $abc$-space. This is a finite complement certified by explicit allocations, not extrapolation from sampled matrix ranks.

Under Friedland/Workstreams/RECT-H3/2026-12-16 use FIRST_GAP §1 at 86a6ee8426471beec4089b22aa4eda229bd8e4aa, THIRD_GAP §1 at 141001c10a68f0a6627a01fb447b7a6a893048dd, and SPLIT_LADDER §§1–4 at 1660eff1a996e3ec08a68beabc19a621409667b0. The first and last supply the genuine full-pivot residual and the simultaneous unguarded receiver test. We spell out the two minor changes to the charged packets: a distinct-color packet may send different pairs to different targets, and one small packet instead uses three scalar colors of multiplicities $2,1,1$.

## 1. Rows and charges

Let $L=a+b-2,\ R=\lceil abc/(L+c)\rceil$. On cyclic owners $i=0,\ldots,a-1$ take
$$
 M_i=\lfloor(i+1)R/a\rfloor-\lfloor iR/a\rfloor,\qquad
 K_g=b-M_g,\qquad d_i=M_i-K_{i+1},
$$
$$
 e_g=c-M_g-M_{g-1},\qquad N_g=R-M_g-M_{g-1},\qquad
 X_g=K_ge_g-N_g .
$$
All $K_g,d_i,e_g$ are positive and $\min M_i\ge\max K_g$ here. The full destination of $i$ is $f=i+1$. All packets at one donor use disjoint labels. The data in packets31.json are records $[a,b,c,\text{packets}]$, with each packet $[i,m,j,q,t]$ of length $m$ on donor $i$. Its list $t$ names destinations other than $i,f$. Local label indices start at zero.

**Plain, $j=d_i$.** Use SPLIT_LADDER with $k=m-q\ge j+1$ core labels and $0\le q\le j$ tails, the first $j$ entries of $t$ the core colors and the next $q$ the tail colors. At core evaluation $h$ use the $j$ smallest other core indices $l$, delivering each derivative to $t_{\min(h,l)}$. At tail $h=0,\ldots,q-1$, deliver one derivative to $t_{j+l}$ for each $0\le l<h$ and $j-h$ core combinations to $t_{j+h}$. The full charge is zero.

**Charged.** In FIRST_GAP (1) write $Y_i$ for the middle columns, $P_f$ for the quotient by the full recipient's middle span, and $W_i=\ker(P_fY_i)$. On a common open every restriction to $d_i$ coordinates is invertible. For a charged packet, let $J_h$ consist of the other labels whose partial velocity vector differs from that of evaluation $h$ within the packet. We use $|J_h|\ge d_i$; the charge is
$$
                  \sum_h (|J_h|-d_i).
$$
The whole charge at donor $i$ must not exceed $[-X_f]_+$. As in FIRST_GAP (4), this suffices for surjectivity from the ordinary dependencies at $f$ to the direct sum of coefficient quotients
$$
         \bigoplus_{\text{charged packets at }i,\ h}
              \mathbf C^{J_h}/(W_i|_{J_h}).
$$
Indeed for each summand omit any $d_i$ coordinate vectors; the remaining coordinate classes are a basis. For a representative indexed by $l$ use a separate exterior label with third factor $z_{ih}$ and projected middle factor $P_f y_{il}$. Its ordinary row is zero after the full third quotient at $f$, and its lift supplies this class up to sign. At least $K_fe_f$ independent choices of exterior labels remain for a full ordinary base. This witnesses the required rank on the full ordinary-rank chart before any receiving projection. The test is open on the original generic data and does not assert that the different receiver specializations coincide.

Use separate slope centers and a vanishing packet scale as in SPLIT_LADDER §2; after packet separation the additional common small factor on plain velocities removes them from the charged overflow rows. The plain kernel rows are divided by that factor beforehand. At fixed internal parameters the ordinary dependencies, together with the $W_i$ rows, now supply each charged coefficient coordinate separately, **before** taking the image under the joint divided-difference map. This only uses surjectivity onto the displayed quotients: subtract the kernel-row images of any unwanted restricted vectors, then project. There is no need to postulate independent middle images or to reuse an ordinary dependency.

* If $j=m-1>d_i,\ q=0$, then $|t|=m-1$. Choose within-packet slopes $u_l=\rho^{m-l}$ and partial velocity vectors $V_l=\rho^l E_{t_l}$, where $E_g$ denotes the unit direction at $g$ and the last color is extended arbitrarily among permitted targets. They are pairwise distinct for $0<\rho<1$. Thus $|J_h|=m-1$ and the charge is $m(m-1-d_i)$. At fixed nonzero $\rho$ extract the individual coordinate images just proved available. For $l\ne h$ the vector $(V_l-V_h)/(u_l-u_h)$ has leading term $-\rho^{l+h-m}E_{t_{\min(l,h)}}$. Multiply each extracted row by $-\rho^{m-l-h}$, then send $\rho$ to zero. The result is one pure crossed product for every ordered pair, at precisely the indicated target. The last color never enters a leading term.
* If $j=-1$, then $m=4,\ d_i=2,\ q=0$ and $t$ contains a single target. Use distinct slopes and velocity scalars $(0,0,1,2)$ along that target. The numbers $|J_h|$ are $2,2,3,3$, hence the charge is two. At each evaluation precisely the products at other colors are extracted after division by nonzero scalar factors. This gives ten derivatives, not twelve.

## 2. Simultaneous receivers and verification

At every visited receiver reserve all $m$ labels of a packet. Assign them to distinct slots among $e_g$, counting weight one for the ordinary product of each label plus the number of derivatives there. The decoder sorts each packet's list decreasingly and processes these lists in decreasing lexicographic order, assigning the largest weight to the currently least occupied slot, the next to the second least occupied, and so on. It checks all actual loads $\le K_g$ and all derivative deliveries $\ge X_g$.

The unguarded argument of SPLIT_LADDER §4 now applies: charged entries are pure products at distinct middle coordinates within one evaluation, with none the ordinary coordinate, and their entire support is reserved. They therefore do not affect the reverse cyclic conditioning for plain combinations; disjoint packets at one donor still use disjoint coordinate supports. For each receiver the unused exterior ordinary labels fill any remaining slots by the same argument, since the delivery is at least $X_g$. The full-pivot, coefficient-surjectivity and receiver tests are finitely many nonempty opens on the same irreducible parameter space. The rescalings occur before the corresponding limits. Reversing them proves the rank for genuine affine tangent spaces. A nonzero full minor has integer coefficients and degree at most $2abc$, giving an integer witness on the usual grid by coordinatewise interpolation. Dimension count gives the matching generic rank lower bound.

**C.** Run python3 packets31.py with assertions enabled beside packets31.json and compare packets31.log. The decoder regenerates each evaluation's list directly and verifies the ordered key set, donor sizes, permitted targets, normalized derivative count, available charges, and slot tests. The 31 triples use 481 plain and 22 charged packets (18 complete, four with multiplicities $2,1,1$), total charge 111 and 15,758 derivatives. Only seven triples use ordinary dependencies, listed separately in the log. Selection of this finite list from the entire H3 domain is a separate step of the surrounding sieve; this note alone makes no coverage assertion beyond its exact keys.
