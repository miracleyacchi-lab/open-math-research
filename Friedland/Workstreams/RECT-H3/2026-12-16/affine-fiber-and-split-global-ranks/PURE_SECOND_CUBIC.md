# Compressed pure-second interpolation by a rational cubic

**M.** Work over the complex numbers. Let $A,B$ have dimensions $a,b$, and take $r$ generic radial labels $R_i=x_i\otimes y_i$ in $A\otimes B$, with $E=ab-r$. Let $W^*=(A\otimes B)/\langle R_i\rangle$, and $U_i\subset W^*$ the projected image of $x_i\otimes B$.

**Local theorem.** For integers $e\ge1,\ q\ge1,\ 0\le s<e$, put $t=qe+s$. Suppose
$$
 a\ge q+7,\qquad t\le\min(b,r),\qquad tb\le eE.
$$
For any specified $t$ labels with generic codes $z_i\in D=\mathbb C^e$, the spaces $U_i\otimes z_i$ sum directly with total dimension $t(b-1)$. In particular, if the pure second parts of $J_i$ have dimension $m-n_1$ and their sum in $W^*$ has dimension at most $H$, then $t(m-n_1)\le eH$. This uses no bound on $s$ in terms of $a$.

This extends the method in 2026-12-15/linear-width-and-upper-color-second-layer/INTEGRAL_PART_PENCILS.md (base fc4491bbedbd05bc0d8fc3bcf819d26e5ab588f9). We use a slightly stronger budget $tb$ rather than $t(b-1)$; the new part is removal of the growing first-axis cost. The argument does not assume independent auxiliary planes.

If $s=0$, divide into $e$ batches of $q$ and give each batch its own code coordinate. The $q$ first vectors of a batch are independent, and the $r-q$ other radial pairs remain independent in the quotient of size $(a-q)\times b$ since $E\ge qb$. This proves directness for each batch on simultaneous nonempty opens. Hence assume $s>0$.

## Actual coordinate specialization

Split off in $A$ a $q$-plane with basis $d,e_1,\ldots,e_{q-1}$, a four-plane, a two-plane, and a line $\mathbb Cw$. Use the following $t$ labels:
* $q-1$ ordinary groups of $e$ labels each, with first factors $e_h+\lambda_{hk}d$ for $1\le k\le e$, distinct scalars within each group;
* $e$ main labels in the four-plane, at $(1,\theta_i,\theta_i^2,\theta_i^3)$, where $\theta_i=\tau^i$ for $1\le i\le e$ and $0<\tau<1$;
* $s$ extra labels at distinct projective points of the two-plane.

Give all $t$ labels different coordinate second factors. Use full-spark codes in $D$, taking the main codes as a basis, the extra code matrix $C$ then having size $e\times s$. Each $s$-row minor of $C$ is nonzero: supplement those $s$ columns by the complementary $e-s$ main codes.

At every second-coordinate column $\ell$, choose a quotient of $A$ onto $q+1$ coordinates, called the $q-1$ ordinary axes, the main axis, and $w$. Always map $w$ to $w$. At a column carrying a selected label, its own first factor must lie in the kernel. Assign to every column a cyclic interval $S_\ell\subset\{1,\ldots,e\}$ of size $s$, using successive groups of $s$ entries of the periodic list $1,\ldots,e,1,\ldots$. Thus each index occurs at most $H_0=\lceil bs/e\rceil$ times.

For a nonwrapping interval take $T$ the midpoint of its endpoints and put
$$
 g(\theta)=\theta^2+\tau^{2T},\qquad f(\theta)=\theta.
$$
For an interval wrapping through $e,1$, write it $[1,u]\cup[v,e]$ with nonempty gap, take $T=(u+v)/2$ and interchange $f,g$ in that formula. On the four-plane use the functionals represented by $g,f$ in the main and $w$ coordinates, respectively. If the column is owned by a main label $j$, multiply **both** polynomials by $\theta-\theta_j$ before using them, so they still have degree at most three. Thus every remaining main label has nonzero main coordinate with unchanged ratio $f_i/g_i=f(\theta_i)/g(\theta_i)$; use the uncancelled expression for the ratio also at $j$.

Map each $e_h$ to the corresponding ordinary axis, and $d$ to zero, except if the column has an ordinary owner $(h_0,k_0)$. In that case send $d$ to axis $h_0$ and $e_{h_0}$ to $-\lambda_{h_0 k_0}$ times that axis. Thus all groups except $h_0$ have their full pivot axes, although they can also contribute to $h_0$. The surviving $e-1$ labels in $h_0$ map nontrivially to their own axis. Send the two-plane to the main axis by a functional nonzero on all extra labels except an extra owner, if any, which it kills. If there is an ordinary owner, also send this two-plane to the deficient ordinary axis by a functional nonzero at all extra labels. Unused dimensions can be sent to zero. These are surjections (the main four-plane functional is nonzero, all ordinary axes occur and $w$ survives). In each column take a basis of the kernel, including the prescribed owner if present, as genuine radial first factors paired with this column. We have so far used $(a-q-1)b$ independent radial labels.

## Column pivots and the common residual arm

In each column take the projected pure arms of every selected label except the owner; these are exactly the columns for its projective second velocities. Consider a linear combination which vanishes on the $q$ non-$w$ axes. Ordinary coefficients are all zero in every full ordinary group, by the code basis on its axis. In the deficient group, if present, the $e-1$ independent codes determine the remaining coefficients uniquely if solvable. Let $u\in\mathbb C^s$ consist of the extra coefficients scaled by the nonzero main-axis evaluations, with zero inserted for any extra owner. The main-axis equation now says that the scaled main coefficients, with zero for an omitted main owner, equal $-Cu$. Thus the remaining $w$ component equals
$$
 -\operatorname{diag}(f_i/g_i)\,Cu,
$$
even at an omitted main owner. This is injective in $u$. Consequently all projected arms are independent and their span meets $w\otimes D$ only inside $w\otimes M_\ell$, where $M_\ell=\operatorname{diag}(f_i/g_i)\operatorname{im}C$. Only containment is needed: the deficient ordinary equation can impose further constraints, not new freedom.

As $\tau\to0^+$, $M_\ell$ tends to the coordinate $s$-plane on $S_\ell$. Indeed the exponents of the ratios are $-T+|i-T|$ for a nonwrapping interval and $T-|i-T|$ for a wrapping interval, with nonzero leading coefficients. The $s$ smallest exponents are exactly the designated indices, strictly separated from the others. The corresponding determinant of $C$ is nonzero, so the normalized Plücker coordinates tend to this coordinate plane.

Add $b-H_0$ genuine radial labels $w\otimes Y_j$ where the $Y_j$ are columns of a $b\times(b-H_0)$ Vandermonde matrix on distinct parameters. Tensored with $D$, these are independent modulo $\bigoplus_\ell w\otimes M_\ell$ in the limit: each code coordinate is tested at at least $b-H_0$ surviving columns. This independence is open on the Grassmannians, hence holds for a common sufficiently small positive $\tau$. It implies independence modulo the true projected pure arms by the containment just proved. The total number of radial pairs is
$$
 (a-q-1)b+b-H_0=ab-\lceil tb/e\rceil\ge r.
$$
Keep all $t$ selected pairs and discard excess nonselected pairs. Independence survives by deletion of columns in the combined radial-times-$D$ and selected-arm matrix. The resulting nonzero minor proves the generic assertion.

## Unbounded-aspect global stationary exclusion

**M.** In strict rectangular H3 with $c>L=a+b-2$ and $a\ge13$, there is no nonzero true tangent relation whose projective first velocities all vanish. Hence any generic defect would have $n_1>0$. This does not exclude a mixed-velocity defect.

Indeed $r=\lceil abc/(L+c)\rceil>ab/2$, $E=ab-r\ge L$, $v=E/b\in[1,a/2)$, so $q=\lfloor v\rfloor$ satisfies $q+7\le a$. Split the third space into $J=\lceil c/\lfloor b/v\rfloor\rceil$ blocks of positive sizes $e\le\lfloor b/v\rfloor$. Then
$$
 J\le 2cv/b+1\le4a+1,\qquad
 cv-r=\frac{r(a-2)-\sigma}{b}>\frac{a(a-4)}2>4a+1,
$$
using $\sigma=rL-cE<L+c<ab$. Consequently $\sum_e\lfloor ev\rfloor\ge r$ over these blocks. Assign all labels to blocks respecting these capacities. For each block apply the theorem at $t=\lfloor ev\rfloor\le b<r$, then keep only the assigned arms, retaining the same $r$ radial pairs. Each resulting condition is a nonempty open in the common space of pair labels and block-specific codes, so all hold simultaneously by irreducibility. Their direct sum gives injectivity for the projective second arms modulo all radial pairs tensored with the third space. A remaining relation of third arms alone is impossible by radial independence. This witnesses generic injectivity on the original factors. The contact-lift theorem (2026-12-15/uniform-high-rank-contact/LIFTS.md at the same base) then gives $n_1>0$ by relabelling symmetry when $\nu+\sigma>0$.

For contact estimates the single block $e=\lfloor b/v\rfloor$, $t=\lfloor ev\rfloor$ yields $H\ge(t/e)(m-n_1)$ with $0\le v-t/e<1/e\le2v/b$. In particular $c(v-t/e)/a^2\le4/a$ uniformly. No finite experiment, Lean acceptance, or unrestricted H3 conclusion is invoked.
