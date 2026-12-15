# Variable deficit and arbitrarily large violations of the old carry bound

This addendum uses the packet, matching, normalized lift and incidence lemmas of the accompanying small-bin negative-transfer paper (sections 2–5), with the same underlying dependencies. It is a second general theorem, not a change of letters in the Euclidean division. Throughout $L=qJ+R$, $0\le R<J$, $J=tL-E$, $t=s+1$, $W=s(s-1)$ and $r$ is the critical number of labels.

**Theorem.** In the same strict negative region $f(s)<E<f(t)$, $E>sL$, $t\le a$, suppose there is an integer $2\le d\le s/50$ such that
\[
 h=t-d,\quad w=h(h-1),\qquad 12d\le G_d=J-dR\le(dq+1)w .
\]
Then the original H3 conclusion holds, without restrictions on parity or the divisibility of $u=tc-r$ by $d$. In particular the old ratio $(J-R)/(qW)$ need not even be bounded. The displayed existence condition is not proved universal.

## Groups and the exceptional larger low group

Write $u=Md+e$, $0\le e<d$, and $\eta=1$ if $e>0$, zero otherwise. Use $M$ low groups of size $h$ and, if $\eta=1$, one low group of size $h'=t-e>h$. Give all remaining slices high groups of size $t$. This uses precisely $tc-u=r$ labels. Put
\[
 p=uq+\lceil uR/J\rceil=\lceil uL/J\rceil\le c,\quad
 m=\lceil uR/J\rceil,\quad n=M-m .
\]
Then $n\ge uG_d/(dJ)-2>3$ since $u>(J-3)/2$, $J\ge s(s+1)+1$, $s\ge100$. Give the first $m$ regular targets $dq$ private highs each and the last $n$ regular targets $dq-1$ each. Give the optional exceptional low group $eq-1$. This uses $p-M-\eta$ private highs.

In each private high group take a repeated set of $h$ labels with weight zero and **$d$** exceptional labels with pairwise distinct nonzero first-order weights, all moving toward the private target. At least the $w$ repeated ordinary relations remain available at second order. Use the first-order map on a complement in the group kernel, of size $J-w$; we do not assume these images independent. Their needed joint rank is proved below using lifts. Each low contributes a base packet of the same size $w$, and the exceptional low has in addition
\[
 X=h'(h'-1)-w\quad (X=0\text{ if absent})
\]
directed crosses. Send all $X$ to a fixed one of the last $n$ regular targets, denoted $Z$. This works simultaneously with the base packet: partition the exceptional low into one block of size $h$ and the remaining singleton blocks, assign distinct scalar multiples of the $Z$ direction to the blocks and superimpose the whole base packet on the large block at one further small order. Thus all interblock edges go to $Z$, and every intrablock edge goes as prescribed by the base packet. This is the same genuine divided-difference operation as in section 2.

For a target of size $t-j$, with $l$ high donors, its pre-ordinary demand is
\[
 \kappa_{t-j}-l(J-w)=jL-(l+1)(J-w)+(t-j)(t-j-1)-w.
\]
Therefore the base-packet demands after subtracting the $X$ tests at $Z$ are
\[
 (dq+1)w-G_d\quad(m\text{ targets}),\quad
 K=dq\,w+dR\quad(n\text{ targets except }K-X\text{ at }Z),\quad
 eq\,w+eR+X\quad(\text{optional}).
\]
They sum to $uL-p(J-w)\le pw$. Since $0\le X\le2sd<w$, both $K-X$ and the exceptional low demand if present are at least $w$, and no demand exceeds $K$. Pair odd demands, requiring $Z$ if odd to pair with another last-list target (at least one exists since $X$ is even and $n\ge4$). Round at most one unmatched odd demand up. These choices ensure the exceptional low is never the partner of $Z$.

## Packing and source assignment

Use section 2 with $h$ labels and $T=w-2$. The free-unit argument in section 3 applies verbatim with $p$ templates, $M+\eta$ bins and packet size $w$. Set $A_0=dq+dR/w+1$. Only first-list bins can be initially tiny; this requires $G_d>dq\,w$. When such bins exist, write $D=G_d-dq\,w\in[1,w]$. As before their total initial shortfall is at most $m(D+1)$. During the shortfall algorithm take complementary pieces from the least-used still-large bin among the last $n$ targets **excluding $Z$**. There are $n-1\ge uG_d/(dJ)-3$ such bins initially, and
\[
 \frac m{n-1}\le\frac{dR+3d}{G_d-9d},\qquad
 \frac{D+1}{G_d-9d}\le\frac{w+1}{3w-9d}<0.35.
\]
The second inequality uses $dq\ge2$ and monotonicity of $(D+1)/(dq\,w+D-9d)$. Each of those bins removed from the large list costs initial excess at least
\[
 Y=(dq-1)(w-2)+dR-3-2(dR+1)/w\ \ge\ 0.95(dR+3d),
\]
using $w\ge(0.98s)^2$, $d\le s/50$. Thus more than half that list remains available. The number of complementary pieces at one bin is at most $1+2(M+1)/(n-1)\le6A_0$, by $M=m+n$, the preceding ratio and $G_d>dq\,w$. The terminal concatenation, ordinary free units and incidence bounds $10A_0,12A_0$ of section 3 follow unchanged. If there were no tiny bins just concatenate the demands; no ratio bound is required.

The bridge assignment and Hall argument of section 4 apply: $p-B\ge uq/2$ for $B$ bridges and $A_0/(qJ)\le d/J+d/w+1/(qJ)<1/250$. The private high count per target is now at most $dq$. In addition forbid the exceptional low as source for the shared edge at $Z$ if paired. This adds at most one forbidden incidence per side to the previous bounds $8+2dq,24A_0+1$. Since $Z$ is not its own source or the source's partner for the $X$ tests, all clean conditions still hold. No extra disjointness is needed between those $X$ entries and base tests from the same group because the edge sets are disjoint.

## Actual simultaneous rank

Use the normalized two-target specialization and unique private lifts in section 5. Within any private high, the weights force precisely the $t(t-1)-w$ directed crosses outside the repeated block by row/column compatibility. If $G_i$ is proportional to nonzero $F$, at most $h$ donor labels can have weight equal to that scalar, so at least $d$ additional labels are killed separately. Together with the owner's at least $h$ labels this kills $F$ even omitting one specialized radial, because $f(t)-E=\delta\ge1$. This is why all $d$ exceptional weights are used.

Count the $X$ entries if incident within the full exceptional-low rectangle. In the exterior count allow a whole extra $s$ labels for that rectangle. The bound on fixed labels becomes
\[
 r-N\le 2s+dqt+12A_0s+3
 \le q(21ds+4)+12dsR/w\le L-4s .
\]
Indeed $d\le s/50$, $s\ge100$, $w\ge(0.98s)^2$ and $J\ge s(s+1)+1$. Since the owner size is at most $s$, the same rectangle tests and three-cell lift calculation still apply. With $C$ equal to $l(t(t-1)-w)$ plus all ordinary tests at that target including any $X$ and one normalized shared test if paired (discard one excess if rounded), we have $\kappa_{\rm owner}-C=l\delta$. This follows directly from the pre-ordinary demand above. Hence $F$ has $N+\kappa_{\rm owner}-C$ parameters before exterior tests and each lift has at most $N-\delta$.

The proper-span estimates still hold since $\kappa_{\rm owner}\le dL$, $N>ab/3-2b>dL+4$ and $f(2t)-E=t(L-3t+1)+\delta>dL+4$ when $2t\le a$. For a varying-ratio dependence of size $2\le j\le l\le dq$ the required difference is at least
\[
 N-\kappa_{\rm owner}+C+(j-2)\delta-j(2(a-t)-1)-(b-2t)
 \ge ab/3-(2d+3)b-4dab/J>0.
\]
Use $a\ge2s+1$, $d\le s/50$ and $q\le2b/J$. Thus section 5 gives joint injectivity on all singles and clean pairs, not only a separate per-donor estimate. The same open intersection, genuine regularized minor and grid lemma conclude H3.

## Unbounded violation in actual strict formats

For every $d\ge2$ and $s\ge50d$, put $t=s+1$, $a=(d+1)t$, $J=t(a-2)$, $w=(t-d)(t-d-1)$,
\[
 R=\lceil J/d\rceil-w,\quad L=J+R,\quad b=L+2-a,\quad c=dL.
\]
Then $0<R<J$, $q=1$, $b\ge a$ and $b<c$. Since $b-1=L+1-a>L/2$ and $a-1>2d$, the upper strict inequality holds too. Also $r=dtb$ exactly, $E=tb=tL-J$, $J>t(t-1)$, $E>sL$, and $dw-d<G_d\le dw$. Thus the theorem applies. Here $J-R\ge(1-1/d)J+w-1$ while $W=s(s-1)$, so $(J-R)/(qW)$ tends to infinity with $d$. This illustrates the general theorem; it is not a claim that the examples are outside every other approach.
