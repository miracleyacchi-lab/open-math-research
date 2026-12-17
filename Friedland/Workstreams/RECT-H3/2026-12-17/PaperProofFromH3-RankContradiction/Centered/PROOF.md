# CENTERED: one physical configuration for the Hall and paired constructions

**Scope.** This proves the geometric implication used in both negative-budget branches of `CENTERED`/`NARROW_WINDOW`, without a Lean dependency. The arithmetic replay is separate. It does not claim any other H3 branch.

## 1. The actual rows that survive

Let $A=\mathbf R^a,B=\mathbf R^b,C=\mathbf R^c$. All index arithmetic on the owners is modulo $a$. Owner $i$ has $M_i$ labels, each with raw middle and third vectors $(y_{ij},z_{ij})$; their lists are $Y_i,Z_i$. Assume
$$
\sum_i M_i=R,\quad 0<M_i<b,\quad K_g=b-M_g,\quad
d_i=M_i-K_{i+1}\ge1,\quad e_g=c-M_g-M_{g-1}>0,\quad
M_i\ge K_g\text{ for all }i,g.
$$
Write $P_g:B\to B/\langle Y_g\rangle$ and
$Q_g:C\to C/\langle Z_g,Z_{g-1}\rangle$.
Require $Y_i$ independent, $Z_g\cup Z_{g-1}$ independent, and every
$K_{i+1}$-column minor of $F_i=P_{i+1}Y_i$ nonzero in a quotient basis.
These are nonempty open conditions on the raw, independent coordinates:
each designated minor has a witness by choosing its designated $y$'s to
project to a basis, and finitely many real nonzero polynomial conditions
can be satisfied together. Thus $W_i=\ker F_i$ has dimension $d_i$;
its projection to any $d_i$ label positions is an isomorphism by
solving on the complementary minor.

For a label $j$ at owner $i$, use the *actual* first vector
$$
x_j=e_i+\delta\big(s_j e_{i+1}+\theta V_j\big),
$$
where $V_j$ has coordinates only in allowed receiving owners (other
than $i,i+1$). The symbols $s_j,V_j$ will be fixed functions of small
real parameters and of the chosen packet schedule, not functions of the
receiving quotient. For each evaluation label $v$ at the same owner and
$j\ne v$, subtract the middle arm at $v$ in direction $y_j$ from the
third arm at $j$ in direction $z_v$, then divide by
$\delta(s_j-s_v)$. The resulting genuine vector is
$$
\left(e_{i+1}+\theta\frac{V_j-V_v}{s_j-s_v}\right)
 \otimes y_j\otimes z_v.
$$
The omitted diagonal column is the first-arm vector
$e_{i+1}\otimes y_v\otimes z_v$. In the combination with coefficients
$w\in W_i$, the $e_{i+1}$ component is in
$e_{i+1}\otimes\langle Y_{i+1}\rangle\otimes C$.
If $Y_{i+1}u=Y_iw$, subtract the actual third arms of the successor
with weights $u$ and direction $z_v$. After division by $\theta$
and then the limit $\delta\to0$ at fixed $\theta\ne0$, the result is
the single joint vector
$$
\sum_{j\ne v}w_j\frac{V_j-V_v}{s_j-s_v}\otimes y_j\otimes z_v.       \tag{A}
$$
The choice $u$ exists by $F_iw=0$; it is not an extra derivative,
and the successor-arm error before the $\delta$-limit is
$O(\delta/\theta)$ for fixed later parameters.

In that same first limit the genuine ordinary first arms and all own
middle/third arms remain. The normalized differences with arbitrary
$w$, without compensation and without $1/\theta$, give, on the next
limit $\theta\to0$, pure full pivots at $i+1$.
Surjectivity of $F_i$ fills its $M_i$ incoming third-head
coordinates modulo its own $Y_{i+1}$. Together the own and incoming
heads leave precisely
$$\bigoplus_g e_g^A\otimes(B/\langle Y_g\rangle)\otimes(C/\langle Z_g,Z_{g-1}\rangle),$$
where $e_g^A$ denotes the owner basis vector, not a dimension.
Thus it suffices to fill these residual spaces using the exterior
ordinary rows and (A). No kernel of the ordinary rows or overflow
directions are required.

## 2. Packet geometry, including the Hall exceptions

Use distinct real centers for all disjoint packets and unused labels
within a donor. In a packet write $s_j=\lambda_A+\eta u_j$ and
$V_j=\eta\widetilde V_j$, where $\eta$ is another small parameter;
use zero velocity on unused labels. After the previous two limits, take
$\eta\to0$ at fixed internal parameters. This erases the cross-packet
terms of (A) and leaves the internal divided differences unchanged.
An omitted-label correction used to choose $w\in W_i$ does not become
a new output term after this limit. Each packet can now be processed
using separate inner parameters; a finite list of such limits is
permitted.

**Ordinary split packets.** For $d=d_i$, take $k\ge d+1$ core and
$0\le q\le d$ tail labels. One real parameter $\tau$ and then
one $\rho$ realize all core/tail assignments simultaneously:
$$
(u_j,\widetilde V_j)=
(\tau^{Pq}\rho^{k-j},\tau^{q+1}\rho^jE_{\alpha_j})
\quad(1\le j\le k),\qquad
(u_h,\widetilde V_h)=(\tau^{P(q-h)},\tau^hE_{\beta_h})
\quad(1\le h\le q),\qquad P>d.
$$
Here $E_\alpha$ is a target owner axis. At a core evaluation $v$,
divide by the common internal scale $\tau^{q+1-Pq}$; tail terms
vanish as $\tau\to0$. The leading core difference after that is
$-\rho^{j+v-k}E_{\alpha_{\min(j,v)}}$. Set $w$'s restrictions to
the $d$ earliest nonself core positions to the unit vectors and
divide each row by its selected power. Other nonself positions have
larger exponent and vanish; the selected positions belonging to other
rows had exact zero coefficients. At a tail evaluation $h$, the
three leading families (earlier tail $r$, core, later tail $s$)
have powers $r-P(q-h),h-P(q-h),h-P(q-s)$, respectively. The
directions are $E_{\beta_r},E_{\beta_h},E_{\beta_h}$ up to sign.
Earlier-tail coordinate selection gives pure rows. On the subspace
$w_r=0$ for all earlier tails, the core-coordinate restriction is
injective: vanishing on the core makes at least $d$ coordinates zero.
Rescale this remaining $d-h+1$ dimensional list by the middle power.
Its output coefficients are independent combinations on the core,
all aimed at one receiver. This dependence is solely on the donor and
successor middle vectors. It is not an assertion about independence
after projecting onto the receiver.

**Stripping leading anchors.** To strip $n<d$ leading anchors from
$p$ labels, use a smaller outer-internal parameter $\epsilon$.
On the residual labels take
$(u_v,\widetilde V_v)=(\widetilde u_v,\epsilon^{n+1}\widetilde V'_v)$,
with their slopes fixed, distinct and nonzero during this limit. For anchor $j$ set
$(u_j,\widetilde V_j)=(\epsilon^{n+1-j},\epsilon^j E_{\alpha_j})$.
At a residual evaluation the anchor terms have respective leading
powers $1,\ldots,n$, with nonzero coefficients, and the residual
terms have common factor $\epsilon^{n+1}$. By restriction to anchor
coordinates and then to its kernel, this supplies the $n$ separate
anchor rows and an exact residual packet of class $D=d-n$.
At anchor evaluation $h$, the other anchors have powers $j+h-n-1<h$,
strictly ordered in $j$; they supply separate pure columns using unit
restrictions. The remaining $D+1$ coefficient vectors vanish on the
other $n-1$ anchors. Their leading output at power $h$ is the
residual list
$-\sum_v w_v\,y_v/\widetilde u_v$ at target $\alpha_h$.
The restriction to any $D+1$ residual positions is an isomorphism
because these positions together with the other anchors form $d$
positions. If the inner packet uses a split ladder, take unit
restrictions on the first $D+1$ core labels and multiply each row
by its own selected residual slope. Cross terms on those positions
are zero and the ratio to every *unselected* residual slope tends to
zero in the core/tail order above. If the inner packet uses the
two-pair choice below, all limiting slopes are finite and nonzero:
the diagonal weighting preserves independence. Thus anchor rows and
ordinary rows have disjoint coordinate support from residual
combinations, and all lists at a fixed evaluation are independent
in coefficient space. Anchor $j$ contributes one at each later
evaluation and $d+1-j$ at its own: exactly $p+d+1-2j$ derivatives.

**The exceptional split of size four.** The sole special local
two-destination realization needed in anchor splitting is a class-two
residual packet on four labels. Divide the labels into two pairs.
Give them distinct slope centers 1 and 2, with within-pair differences
$\tau^2$, and velocity centers $0,E_B$, with within-pair differences
$\tau E_A$. At each evaluation use one row with a unit mate
coordinate and multiply it by $\tau$: the limit is the pure mate
at target $A$. The kernel line vanishing on the mate has a nonzero
restriction on the opposite pair, by the two-position test.
Its cross differences tend to $E_B$ and hence give a nonzero
opposite-pair combination at $B$. Each receiver gets one
derivative at each of the four evaluations. The ordinary coordinate
is absent from both derivative supports.

The resulting structural fact, used below, is stronger than a list of
counts: at any evaluation and receiver the coefficient vectors,
including the one ordinary coordinate vector, are independent;
different packets of a single donor have disjoint support.
All vectors used above are joint limits of (A), zero at unassigned
receivers, and depend rationally only on $(Y_i,Y_{i+1})$ before receiving
projection (one may choose fixed complementary minors). Signs of
coefficients are immaterial to independence, but the same signed
coefficient vectors are retained when intersecting the receiving opens.

**Why every split of a short flexible group is available.** For a
packet of $p=d+1+r$ labels with $1\le r\le d$, strip $d-r$ anchors.
The residual class-$r$ core-and-tail packet gives exactly the tokens
$1,\ldots,2r$, by the formula for core and tail outputs.
The anchors add tokens $3r+2,3r+4,\ldots,2d+r$.
For $r\ge2$, the consecutive residual tokens make every sum up to
$r(2r+1)$, and the next token is at most this sum plus one. Subsequent
tokens increase by two, less than the increment in the available sum.
Thus the subset sums cover the full interval. For $r=1$ the tokens are
$1,2,5,7,\ldots,2d+1$ of total $T=d(d+2)$. For $d=1,2,3,4$ the
lower halves by elementary addition are respectively $\{0,1\}$,
$[0,3]$, $[0,3]\cup[5,7]$, and $[0,3]\cup[5,12]$.
Thereafter the new token $2d+3$ is at most $T-9$, so $[5,T-5]$
and its translate by the new token overlap or are consecutive.
Use complement symmetry for the top end. Only $4,T-4$ can be
missing. For $d\ge2$ these are supplied by the above two-pair
packet after stripping $d-2$ anchors, all directed to the other side.

For $p=2d+2$, take a core of $d+2$ and $d$ tails: the tokens are
$1,3,\ldots,2d-1$ and $3,5,\ldots,2d+1$. They contain all sums
except possibly $2,T-2$, where $T=d(2d+2)$. In fact for $d=1$
this is direct, for $d=2$ the list $1,3,3,5$ attains
$0,1,[3,9],11,12$, and an interval $[3,S-3]$ stays contiguous
with its translate after adjoining a new token $3\le t\le S-5$.
Increasing $d$ appends tokens $2d+1,2d+3$, which satisfy this
criterion in turn for $d\ge2$. For the possible missing two-token
split, use two disjoint pure cores of $d+1$ labels: a token
of size two exists in each and one suffices for the side of
size two. Reserve the two cores as part of the original group's
single slot placement. Each flexible group now has an actual
split into any given nonnegative margins totaling $dp$.

## 3. One real configuration, not separately specialized target configurations

Assume a *single* packet schedule as above and, for each receiver $g$,
an assignment of all labels of each visiting packet to distinct local
slots (different packets may share a slot). Every used ordinary
label is genuine and costs one; count all arriving derivatives in
slot load and let $D_g$ be their total. Require load $\le K_g$
at every slot and
$$
D_g\ge X_g=K_ge_g-N_g,\qquad N_g=R-M_g-M_{g-1}.
$$
If $p_g$ exterior labels are reserved by all visiting packets, fill
the $K_ge_g-p_g-D_g$ vacancies with distinct exterior ordinary labels
not reserved at $g$. This is possible because their number is
$N_g-p_g$. For each slot/donor the coefficient list is independent:
within its packets section 2, between packets disjoint supports, and
ordinary fillers lie outside every visiting packet. A physical label
is used at most once as an evaluation at this receiver.

Fix $g$ for the purpose of constructing **one local witness**.
Take $Y_g$ independent and $Y_{g-1}$ independent whose image under
$P_g$ spans. Choose the $M_g+M_{g-1}$ head third vectors to be
distinct basis vectors. Choose the third vector of each used exterior
label to be its assigned slot vector in the remaining $e_g$
coordinate directions. Now process the exterior donors
$i=g-2,g-3,\ldots,g+1$ in that order. The successor $Y_{i+1}$ is
already fixed and spans after $P_g$. Independently choose $Y_i^0$
of full raw rank with $F_i^0=P_{i+1}Y_i^0$ full spark: each specified
complementary minor has a witness by surjectivity of $P_{i+1}$, and
full raw rank is a separately nonempty polynomial open on $Y_i^0$.
Fix bases and coefficients depending on this $F_i^0$, and allow
$$
Y_i=Y_i^0+Y_{i+1}T.
$$
Then $F_i=F_i^0$ identically, so those coefficients and their
available compensations remain valid. But $P_gY_i$ runs over
*every* $K_g\times M_i$ matrix because $P_gY_{i+1}$ is onto.
At each slot the independent new coefficient list can be sent to
independent columns modulo the old ones: choose arbitrary images
on that list by extending it to a basis, and use the capacity bound
to make the images independent in the quotient by the old span.
Consequently the rank condition for that slot is a **nonempty**
polynomial open on $T$. Full raw rank is another nonempty open
(it holds at $T=0$); rank $K_g$ of $P_gY_i$ is another by the
same surjectivity, for use at the next step. They intersect because
a finite product of their nonzero real minors is nonzero.
Changing $Y_i$ affects no earlier receiver-test rows: those use
their own and already-fixed successor donors and $Y_g$, not $Y_i$.
Induction fills the $e_g$ slots. Then the ordinary own and full
pivots fill the head at $g$, as in §1.

No assertion is made that these different receivers'
coordinate-slot specializations agree. Instead, take the affine
space of the *same raw* $(y,z)$ variables of all $R$ physical
labels. The common predetermined first motion, the slot allocation
and the coefficient selection at each $(g,i,v)$ are already
chosen; the raw variables are free. A quotient coordinate chart can
be written using a designated nonzero minor of the subspace basis.
Complementary minors similarly give rational kernel coordinates,
including when prescribed coordinates vanish or are a coordinate
unit. At the local witness, choose such charts and a nonzero receiver
minor. Its numerator and all the denominators chosen there are each
nonzero polynomials on this one raw affine space. The receiver $g'$
may use different charts, but it is on the same raw space. Multiply
their finitely many nonzero polynomials and all required head/spark
minors. The product is nonzero and has a real nonzero point. At that
one point the limit rows all retain their geometrical provenance and
fill all residual spaces. In particular, no independent copy of a
middle vector or kernel has been substituted for an actual label.

Finally, a finite spanning list at the innermost limit contains a
nonzero maximal minor. Continuity preserves some such minor for
sufficiently small nonzero inner parameters; apply this argument
backwards in the finitely many limits down to $\delta$.
All row operations at nonzero parameters were combinations of
genuine tangent vectors, so the original tangent tuple has full
rank. An $abc\times abc$ minor of the *original* sum-of-rank-one
Jacobian is now a nonzero polynomial of degree at most $2abc$:
each entry is a product of two factor coordinates. Coordinatewise
interpolation gives a nonzero point on $\{0,\ldots,2abc\}$ in
every coordinate. This real integer matrix is also onto over
$\mathbf C$ and the grid tuple is fixed before any target tensor.
The potentially larger numerator product used to choose raw
$(y,z)$ is not the polynomial interpolated for the official bound.
## 4. Meaning of the exact finite checks

The bounded range is $25\le a\le47$, $a\le b<4a$,
$5\le s=c-L\le L-6$. Write
$E=\lfloor abL/(2L+s)\rfloor$ and let $u$ be determined by
$u(L-u+1)\le E<(u+1)(L-u)$. Cases $E\le uL$ use the frozen canonical
theorem. Otherwise use the quadratic cut $s(s+a+3)\le2(a-7)L$ (Hall)
or its strict complement (paired). No interval is extrapolated.
The domain satisfies the strict H3 upper bound since
$(a-1)(b-1)-(2L-6)=(a-3)(b-3)+2>0$;
also $c>b$ and $E\ge\lfloor ab/3\rfloor\ge8b>3b$.
The increasing values $u(L-u+1)$ bracket $E$ for some
$1\le u<a$ because $L<E<ab/2<a(b-1)=a(L-a+1)$.
The owner counts in the scripts are balanced consecutive rounded
differences. In this range $2R/a-b\ge bs/(2L+s)>1$, hence
$M_i\ge\lceil b/2\rceil$, $d_i\ge1$, $\min M\ge\max K$.
Also $K_i\ge\lfloor E/a\rfloor>0$ and
$d_i<s/2+2/a+1$, so $e_g=a-2+s-d_{g-1}>0$.
These justify the common lemma's geometric hypotheses.

* **Hall guard.** For the chosen $(h,k)$, recipients have integer demand
  $Z_g\ge\max(0,X_g)$ (now a margin, not a third-coordinate list).
  The sum of demands is the supply $\sum_i S_i$, where $S_i=M_id_i$. The exact code checks every
  proper interval inequality for the cyclic $h$-sender neighborhoods.
  For a set of recipients whose neighborhood is all donors, use the
  total supply; otherwise cut at a missing donor. In each connected
  component take the extreme recipient indices and fill intermediate
  holes: this only adds demand, gives the same neighborhood interval
  of length $<a$, and uses a tested recipient interval of length
  $\le a-h$. Integer Hall on unit copies gives transport.
  The packet-length test uses $n=\lfloor(M-h+1)/(d+1)\rfloor$ groups
  at each donor in turn, with $M=M_i$, $d=d_i$. The sender lower
  bound $M\ge(h-1)(d+2)$ implies $n\ge h-1$.
  The two inequalities
  $n(d+1)+h-1\le M\le n(d+1)+h-1+d$ show that a balanced partition
  into $n$ groups has minimum length $\ge d+1$, maximum length
  $\le2d+2$, and its longest $h-1$ groups have length $\ge d+2$.
  Assign the longest groups to be flexible. Place the other groups
  first using pure packets ($q=0$): the $h-1$ flexible groups
  are at least as large as the current group, so the remaining
  demand is at least $h$ times its delivery and some margin
  absorbs it whole. Now if there are $m$ remaining margins and
  $m-1$ flexible groups, let $x$ be the smallest margin. For $m=2$
  split the one group by §2. If $m\ge3$ and $x$ is at most the
  smallest group total $v$, the others have sum at least
  $(m-1)v-x$, so some other margin absorbs $v-x$. Otherwise use
  the largest group total $v$: $x<v$ by the average, and the
  group totals lie in $[d(d+2),2d(d+2))$, giving $v-x<x$.
  Split that group between the margin $x$ and the other, then
  induct after removing both the exhausted margin and group.
  The test also checks the largest packet length fits every $e_g$ and
  $\sum_{i\in J_g}M_i+Z_g+(e_g-1)d_*\le K_ge_g$.
  Adding each visiting packet in decreasing load against the slots
  in increasing old load keeps the spread $\le d_*+1$.
  A load $\ge K_g+1$ would force total
  $\ge K_ge_g+1-(e_g-1)d_*$, a contradiction. Thus actual
  slots, not just a feasible transport, have the property of §3.

* **Paired guard.** One packet uses all $M_i$ labels. For each
  selected tail count and bit mask, the exact decoder recomputes the
  number $z$ of genuine assigned secondary rows at every evaluation
  via the first selected core positions and earlier tails in §2.
  Hence actual per-label loads are $d_i+1-z$ and $1+z$.
  The decoder checks the delivered derivatives at every receiver and
  the load bound at all paired slots, using increasing own list
  against the decreasing other list after padding by zeros.
  Each placement is injective within the corresponding full packet.
  Cases $\min K\le\max d$ are checked by this same rule and
  do not use a separate strict-capacity premise.

Thus the only finite checks here concern integers (Hall cuts, actual
assignment weights, and the domain partition). There is no finite-rank
calculation in the geometry and no premise of simultaneous receiving
rank. The canonical paper theorem is a dependency, not independently
reproved here. This leaves no additional CENTERED geometric condition
in this branch; Lean/official checker verification is outside scope.
