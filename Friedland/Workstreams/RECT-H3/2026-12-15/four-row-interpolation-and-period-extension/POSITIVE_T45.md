# Canonical positive layers t = 4 and 5, including all thin first axes

Paper proof with exact affine arithmetic checks. Dependencies are relative to Friedland/Workstreams/RECT-H3/2026-12-15 at 992ce2b8aaf980c30f398ae8af1ee88a1555aaf0. No new tangent-rank computation, Lean check or claim for all H3.

**Theorem.** Suppose $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $R=\lceil abc/(L+c)\rceil$, $E=ab-R$, $f(t)=t(L-t+1)$. Then the original H3 conclusion holds whenever $t=4$ or $5$, $f(t)\le E<f(t+1)$ and $E\le tL$. In combination with G31 this gives every canonical positive layer for $t\ge4$ in the range $t\le a$.

## 1. Fixed reductions and arithmetic certificate

Use all-equality-layers/PROOF.md G9 when $d=E-f(t)=0$, and sliced-matching-transfer/PROOF.md case 2 when $R\ge tc$ (slice along the third axis with $K=t$). Here $2t+1\le a$ by the arithmetic of G28, low-positive-affine-classes/PROOF.md. For $a\ge3t$ use WIDE_EVEN.md and WIDE_ODD.md, both under non-equality-routing-and-bounded-obstructions; below write O1 for OVERLAP_BRIDGES.md in that directory. We treat $2t+1\le a<3t$, $d>0$, $n=tc-R>0$. Set $g=t(t-1)-d$ and $\sigma=R(L+c)-abc=cg-nL$. Then $g>0$, $c<2L$, $1\le n<2g$ by G28, whose proof uses no lower bound of six on $t$.

For reproducibility, the accompanying JavaScript checks the following finite list of affine classes over **unbounded** $L$. For fixed $(t,a,d,n)$ put $A_0=a-t$, $B_0=-a(a-2)+g+n$. Then $b=L+2-a$, $tc=A_0L+B_0$. Intersect $L\ge\max(2a-2,d+2t+1)$ with the four affine inequalities for $c\ge b+1$, $c\le(a-1)(b-1)-1$, $0\le\sigma\le L+c-1$ and the congruence $A_0L+B_0\equiv0\bmod t$, exactly as in G28. At the start of each progression remove terms with $b\le3a$, $c\le L$ using quadratic-aspect-and-primitive-negative-path/SHORT_AXIS_3A.md for strict inequality on $c$ and the diagonal-threshold-and-larger-defect-free-band boundary proof for equality. This prefix terminates as $b$ increases. The other terms are not individually enumerated.

For every remaining term the certificate verifies the following bounds. For every owner size $1\le j\le t$, put
\[
 A=a-j,\quad B=b-j,\quad D_j=E-f(j)=(t-j)(L-t-j+1)+d,\quad M=t(t-1).
\]
Then for $2\le\rho<\min(A,2t)$ and $\Delta=\lfloor(2t-\rho)^2/4\rfloor$,
\[
 \big((A-\rho)(B-\rho)-1\big)M\ \ge\ (D_j+2M)\Delta. \tag{1}
\]
The difference is affine; the check uses its first value and its slope, even on bounded progressions.

For odd $d$ let $s_0=1$. For even $d$ take $s_0=2$ if $t$ is even and $L$ odd, and $1$ otherwise. Put
\[
 N=\lceil n/(t-s_0)\rceil,\quad v=c-N,\quad s=t-n+(N-1)(t-s_0),\quad T_j=j(j-1)/2.
\]
The certificate checks
\[
 v\ge\max(24,4N+6,5N),\qquad v\ge7N\ \text{if } d\text{ odd and }d>t-1.
 \tag{2}
\]
It checks $N\ge2$ for odd $d\le t-1$, and $\lfloor d/2\rfloor\ge T_s$ whenever $N=1$. For these tests the first two progression terms, if present, cover all parities: after doubling the step all data except $v$ are fixed in these inequalities and $v$ increases.

Counts: for $t=4$ the 162 nonempty progressions lose 136 short and 17 diagonal terms, exhausting 38 progressions; the remaining 59 bounded and 65 unbounded tails pass. For $t=5$ the 685 progressions lose 330 short and 28 diagonal terms, exhausting 169; 332 bounded and 184 unbounded tails pass. The minimum margins in (1) are 59 and 116 respectively, with minimum slopes 10 and 16. The certificate is part of the arithmetic proof; these are not sampled ranks.

## 2. Replacing the wide rank gate at the top stratum

Use the scalar conormal reduction and genuine ordered-star perturbations of G8–G9 and O1. We claim: every target of size $j$ accepts arbitrary external ordinary stars giving at least $D_j$ directed crosses, and two distinct targets may instead use a single shared star of positive weight $w$ if they get at least $D_j-w$ ordinary crosses each and **one endpoint receives no ordinary star from its partner**. Each target participates in at most one shared star. Other overlap is allowed.

For ordinary targets use generic actual marks. For a shared star orient the pair as $P,Q$ with $P$ receiving no ordinary star from $Q$. Let $i$ be its centre, $\alpha\in P,\ \beta\in Q$ be owner labels, and $k$ range over its $w$ leaves. Use O1's specialization $x_i=x_\alpha+\tau u$, $y_i=y_\beta+\tau z$. On the $P$ quotient divide each ordinary row involving $x_i$ by $\tau$, including the radial, and on $Q$ do the transposed operation. At zero the shared crosses separate into $F_P(x_k,y_\beta)$ and $F_Q(x_\alpha,y_k)$. In particular on $P$ the effective first vector at $i$ is fresh $u$ and its second vector is $y_\beta$; on $Q$ the effective second vector is fresh $z$ and the first is $x_\alpha$. No selected entry duplicates a reserved star edge. Both enlarged systems have $R-j$ radial tests plus at least $D_j$ further directed tests, and $(R-j)+D_j=AB$.

For rank one discard the special centre: $R-j-1\ge A+B-1$ by $R=(a-t)(b-t)+t-d\ge L+1$, excluding this rank by genericity. For $2\le\rho<A$ the fractional ordered-star bound of G8 and O1's two overlapping rectangles estimate show that the loss relative to the $AB$ needed scalar tests is at most $D_j\Delta/M+2\Delta+1$ if $\rho<2t$, zero otherwise. Indeed all other groups pay at least $1-\Delta/M$ per directed edge beyond their radials, and the two exceptional groups lose at most $2\Delta+1$ over their requested entries; the bound applies even with excess edges since the fractional rate is nonnegative. These fixed-form cost estimates do not require $a\ge3t$: the effective coordinates at a fixed rank-$\rho$ matrix are unconstrained, as the maps onto its two $\rho$-dimensional factors are surjective. The width assumption in O1's final estimate is **replaced** by (1). Thus the loss is paid by the rank-stratum codimension $(A-\rho)(B-\rho)$; projectivization excludes such matrices for generic marks.

For $\rho=A$ the fixed-rank estimate can fail. Instead fix generic projected **first** vectors. A rank-$A$ bilinear form maps this first space injectively to the dual of the second. For each different effective second vector, all the first vectors paired with it in the equations are linearly independent:
* In an ordinary system each such list is a subset of one donor group of at most $t$ independent vectors, or a single radial.
* On $P$ the only common second vector is $y_\beta$. Its list consists of at most the $t$ first vectors of the bridge donor (including the replacement $u$) and the one radial $x_\beta$; there are no ordinary inputs from $Q$. All are independent since $A=a-j\ge t+1$.
* On $Q$ the second vectors remain separate, with $z$ replacing $y_i$. The first vector $x_\alpha$ occurs in two groups, but in any **one** second-vector list it occurs at most once. Inside the bridge donor it is independent of the other first vectors there; inside $P$ it is its genuine mark.

All these assertions are finite open conditions on actual first factors modulo the given owner's span. The distinct effective second vectors are independent variables on that quotient. For fixed injective form the tests therefore cost their full number in codimension, at least $AB$, against projective dimension $AB-1$. This excludes the top stratum. Separated injectivity gives a nonzero coupled minor at the normalized limit, hence also at some nonzero $\tau$ and generically. The finitely many local opens coexist on the original common factor space; there is no simultaneous specialization assumption.

## 3. Integer packing and orientation

Use $N-1$ owners of size $s_0$, one of size $s$ and $v$ full owners of size $t$. These use exactly $R$ labels. Each size-$j$ donor supplies one star of every weight $1,\ldots,j-1$. A weight $w$ gives $2w$ ordinary directed tests or $w$ tests at each of two linked endpoints. Total directed supply minus demand is $\sigma$ by summing $j(j-1)-D_j=jL-E$. Thus pairing odd demands and rounding up at most one unpaired odd demand fits by parity, with any leftover sent to waste.

For even $d$ use the integer construction of WIDE_EVEN unchanged. All but at most the last small demand are even by $s_0$. For $N=1$ the exceptional bundle fits by (2) and the single-owner check. For $N\ge2$ the small cyclic preloads leave at least two half-units by its displayed bounds ($L\ge4t$). With $H=T_t-d/2$, every numerical packing bound there follows from (2): $v\ge2N+2$, $v\ge3N$ for the profile $\{1,4\}$, and $\lfloor v/2\rfloor\ge2N$ for the four-row $H=2$ exchange. For $H=T_t-1$ use the same twos/threes packing, moving a unit waste to a small bin if needed. No bridge orientation is needed here.

For odd $d$ use WIDE_ODD Cases I–III, retaining its ordinary bundles, with the following choices of pairs **before** assigning bridge donors. All its numerical requirements follow from (2) and the single-owner checks: Case I has $N\ge2$, $v\ge3N$, Cases II and III have $v\ge7N$, $v\ge4N+6$ and $v\ge24$. In particular the regular donor reservations, unit and higher-weight counts, cyclic shifts and descending packing inequalities there hold. When $N=1$ the unique small owner's ordinary stars preload only one full target, and $\lfloor d/2\rfloor\ge T_s$. When $N\ge2$ only the possible nonsingleton small owner supplies stars, all preloaded to the first singleton. Hence every small-small pair admits the required orientation.

In Case I full targets paired at weight $d$ have no ordinary inputs. In Cases II and III the graph of ordinary full-to-full inputs has undirected degree at most four: each donor serves at most two full targets and each full target gets at most two such donors, including in the special $t=4,H=2$ construction (a donor there contributes to at most one bundle of threes or ones-and-threes and one two-twos bundle). If one mixed pair is needed, choose its full member outside the special weight-three class and different from the one possible recipient of a small preload, orienting it as $P$. This works regardless of later ordinary stars sent from that full group to its small partner. If one full member instead needs an unmatched ordinary unit, also choose it outside the special class. Pair small odds among themselves otherwise, leaving at most one unmatched odd overall as in WIDE_ODD.

Match the remaining full members separately within each required weight class, avoiding all ordinary neighbor edges. Normally there is only one even class of size at least $v-1$. In the special $t=4,H=2$ case the first $2p$ bundle targets use weight three, $p=\lfloor(v-\mathbf1_{N=1})/4\rfloor$; this class has at least ten members and the other at least $v-2p-1\ge11$ before requiring even parity. On an even set of size $n'\ge10$ the allowed graph has minimum degree at least $n'-5\ge n'/2$, hence a perfect matching: two unmatched vertices of a maximum matching would have no unmatched neighbors and at most two incidences together on each matched edge (else augment), contradicting the degree sum. Every matched full pair now satisfies §2. The actual bridge donors are assigned by the unchanged per-weight Hall argument of WIDE_ODD: at least three available donors for each used bridge weight, enough in total, at most two excluded per slot and at most one excluded slot per donor. No donor-graph cleanliness beyond the orientation is used. Later packing feeds small bins only, preserving these orientations. This proves global simultaneous allocation on actual labels.

Finally apply the ordered-star perturbation: start each mark on its group's third coordinate, add decreasing-priority monomials toward its prescribed target coordinate or sum of two. For the two appearances of each ordered cross, subtract the genuine arms and divide by the earlier centre's monomial. The later one vanishes in the limit, giving exactly the ordinary or coupled tests above. The radial arms are present throughout. A full nonzero minor persists at nonzero parameters; a full minor of the original tangent matrix has total degree at most $2abc$, so ordinary grid interpolation on $\{0,\ldots,2abc\}$ supplies the required integer witness. This completes the stated layers, not the unrestricted negative-budget or Gale problem.
