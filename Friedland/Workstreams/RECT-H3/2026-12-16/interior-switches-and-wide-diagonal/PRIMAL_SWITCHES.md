# Primal packet switching on the interior long-third strips

**M.** Let $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2<c$, $R=\lceil abc/(L+c)\rceil$, $E=ab-R$, $\sigma=RL-cE$. For each fixed $a$ and integer $2\le q\le a-3$, H3 holds eventually on every sequence $b\to\infty$ with
$$
 \rho=R/E,\qquad (\rho-q)\sqrt b\longrightarrow+\infty,\qquad
 (q+1-\rho)b\longrightarrow+\infty.
 \tag{0}
$$
In particular this includes **every compact interior subinterval of $q<c/b<q+1$**, with no arithmetic, parity or slack restriction. The theorem below gives finite explicit gates. It proves rank of the actual critical tangent matrix and the bounded integer witness, not only a scalar budget. It does not yet cover all widths or the bottom strip.

We use §3, equation (6), of the companion “Dual omission packets with a freely divisible last label” (the universal-switches version), as well as the original sheared G62-R. The latter is 2026-12-15/sheared-multislot-no-cut-gates/PROOF.md and the genuine initial radial difference argument G67 §2 is 2026-12-16/affine-fiber-and-split-global-ranks/SPLIT_GLOBAL.md, both in Friedland/Workstreams/RECT-H3 at d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69. We work over $\mathbf C$.

## 1. The plan and its gates

Use owners modulo $a$, set $\bar K=E/a$, take $K_i=\lfloor(i+1)\bar K\rfloor-\lfloor i\bar K\rfloor$, $M_i=b-K_i$, and assume $0<K_i<b$. At source $i$ use
$$
 F_i=\{i+1,\ldots,i+q\},\quad g=i+q+1,\quad s=i+q+2,\quad
 d_i=M_i-1-\sum_{f\in F_i}(K_f-1).
$$
Call $g$ its primary, $s$ its satellite. The $d_i$ differ by at most one by telescoping the floors. Target $g$ receives the $q$ full groups and its own, with remaining third length and raw derivative demand
$$
 \ell_g=c-\sum_{j=g-q}^{g} M_j,\qquad
 X_g=K_g\ell_g-\left(R-\sum_{j=g-q}^{g} M_j\right).
$$
Then $\sum_i M_i d_i-\sum_g X_g=\sigma$: each full edge cancels the same $(K_g-1)M_i$ on both sides; the remaining identity uses $K_i+M_i=b$. Put $w_g=X_g$ with $\sigma$ added at one target. Solve
$$
 y_g-y_{g-1}=M_i d_i-w_g\qquad(g=i+q+1)
$$
by integral cyclic partial sums translated to minimum zero. Write $y_g=l_i d_i+p_i$, $0\le p_i<d_i$. Designate $l_i$ full switches to $s$ and one mixed switch if $p_i>0$, so $r_i=l_i+\mathbf1_{p_i>0}$ exceptional labels, $n_i=M_i-r_i$ regular. These symbols $y_g$ are scalar transfers, not the middle basis vectors below.

Put $K_-=\min K_i$, $K_+=\max K_i$, and
$$
 J=\max\left(1,\max_{g=i+q+1}
       \left\lceil \frac{K_g\ell_g-n_i(d_i+1)}{\ell_g}\right\rceil\right).
$$
Use the following explicit sufficient conditions, for every $i$:
$$
 \begin{gathered}
 2\le q\le a-3,\quad d_i\ge1,\quad
 1\le\ell_g\le n_i,\quad r_{i-1}+\mathbf1_{p_i>0}\le\ell_g,\\
 K_-\ge J+d_i+r_i+3,\qquad
 n_i\ge\max(2K_++1,\,3d_i+J+1).
 \end{gathered} \tag{1}
$$
They imply all indicated label counts exist. For (0) write $x=\rho-q$. Then $\bar K\asymp_a b$, $M_i=\rho\bar K+O(1)$, $d_i=x\bar K+O_a(1)$, $\ell_g=\rho x\bar K+O_a(1)$ from $c=\rho L-\sigma/E$ and $b=(\rho+1)\bar K$. Hence $M_i d_i-w_g=O_a(b)$, so $r_i=O_a(1/x)$, and $J=O_a(1/x)$ as $r_i(d_i+1)=O_a(b)$. Now $x^2 b\to\infty$ and $(1-x)b\to\infty$ imply (1): in particular $n_i-3d_i=(q-2x)\bar K+O_a(1/x)$ and $n_i-2K_+=(q-2+x)\bar K+O_a(1/x)$. For bounds involving $(1-x)b$ separate $x\le1/2$ and $x>1/2$; in the latter the $O_a(1/x)$ terms are bounded. The remaining differences follow from $n_i-\ell_g=\rho(1-x)\bar K+O_a(1/x)$. This proves the claimed asymptotic scope once (1) is proved.

## 2. Actual switches and the incidence family

Take generic quotient maps $P_j:\mathbf C^b\to V_j$ of dimensions $K_j$ with kernels $U_j$. At source $i$ abbreviate $U=U_i$, $M=M_i,\ n=n_i,\ d=d_i,\ p=p_i,\ r=r_i$. Let $\pi_j=P_j|U$. Use an ordered basis $\Psi:\mathbf C^M\to U$ with columns $u_k$, and let $I$ be the exceptional labels. Impose $u_j\in\ker\pi_s$ for $j\in I$. Use actual middle vectors $u_j+\epsilon^2 u'_j$ with unrestricted $u'_j\in U$ there and the unmodified vectors elsewhere. The own middle spans remain $U_i$; put $x'_j=\pi_s u'_j$. Use distinct slopes $t_k$ and velocities at $F_i$ all equal to $t_k$, at $g$ equal to $\epsilon v_k$ with $v_k$ free, at $s$ the indicator of the exceptional labels multiplied by $\epsilon^{1/2}$, zero elsewhere. Use $\epsilon$ equal to the square of a new parameter, so all row operations are rational. This strict intermediate scale is essential: the unscaled full pivots then have no surviving satellite or primary component.

As in G67 §2 first take the radial limit at fixed $\epsilon$, obtaining the own arms, all separate ordinary rows and genuine differences. Divide each difference at evaluation $j$ involving $k\ne j$ by $t_k-t_j$. After pivoting the full targets modulo their ordinary directions the coefficient plane at the leading order is
$$
 L_j=\{u\in U:\pi_f u\in\langle\pi_f u_j\rangle\ \ (f\in F_i)\}/\langle u_j\rangle,\qquad \dim L_j=d .
$$
Use representatives omitting the $j$th coordinate under $\Psi$. These full pivot ranks are nonempty opens by the common-row witnesses below. Write $D_j=\operatorname{diag}((t_k-t_j)^{-1}:k\ne j;\,0\text{ at }j)$, and define for $j\in I$
$$
 C_j=\pi_s\Psi D_j\Psi^{-1}|_{L_j},\quad
 T_j=C_j\bmod \langle x'_j\rangle.
$$
These are well defined regardless of representative. We require $T_j$ to have rank $d$ at full switches and rank $p$ at the mixed switch $e$, if any. The latter is an incidence condition, not an open condition on unconstrained labels.

On the pivot chart take regular bases of the genuine coefficient kernels near $\epsilon=0$. At a regular label $j$ all satellite leakage is $O(\epsilon^{5/2})$ because it uses columns in $I$. Divide by $\epsilon$ to obtain at $g$ the actual ordinary and $d$ derivative rows with middle vectors
$$
 Y_j,\qquad \sum_{k\ne j}(\Psi^{-1}u)_k
          \frac{v_k-v_j}{t_k-t_j}Y_k,\quad u\in L_j,\qquad Y=\pi_g\Psi.
 \tag{2}
$$
At exceptional labels restore the ordinary $x'_j$ at $s$ by dividing by $\epsilon^2$. Derivative rows divided by $\epsilon^{1/2}$ at $s$ give $-C_j$ modulo $x'_j$ because every exceptional leading column vanishes there. At the mixed label $e$ take the additional $d-p$ combinations in $\ker T_e$; subtract the $x'_e$ component, then divide by $\epsilon$. Here the subtracted component includes its $\epsilon^{1/2}$ factor. The residual satellite error is $O(\epsilon^{5/2})$ before division, because the middle perturbations and the varying full pivot kernels differ from leading data by $O(\epsilon^2)$. Thus these rows give exactly the derivative part of (2) at $g$ restricted to $\ker T_e$. Each such row retains its own label's third vector. Ordinary $Y_j$ at $g$ is available also at every exceptional label; every other exterior target receives its ordinary row. Full targets and own arms give whole slots as usual. This proves actual single-target support of all counted rows.

### The rank-$p$ family

For fixed quotient maps on the expected charts, first choose the exceptional columns and lifts, $x'_e\ne0$, and exceptional slopes. In $X=U/\langle u_e\rangle$ let $O$ be the span of the other exceptional classes. Require $L_e\cap O=0$. On $X$ use a variable operator $A$ with each other exceptional class an eigenvector of eigenvalue $(t_j-t_e)^{-1}$. Then
$$
             T_e=(\pi_s\bmod\langle x'_e\rangle)A|_{L_e}.
$$
Here $\pi_s$ descends to $X$. This is a surjective affine map of the allowed operator space onto $\operatorname{Hom}(L_e,V_s/\langle x'_e\rangle)$ since $L_e\cap O=0$ and $\pi_s$ is onto. Requiring rank exactly $p$ gives a smooth irreducible family: in trivializations it is an affine bundle over the rank-$p$ matrix stratum, which is smooth on pivot charts and irreducible by full-rank factorization. Require $A$ invertible with distinct eigenvalues. The regular eigenlines specify the regular columns modulo $\langle u_e\rangle$ up to nonzero scaling; choose their lifts and define the regular slopes by the inverse eigenvalues plus $t_e$. Conversely these data give precisely the operator induced by $\Psi D_e\Psi^{-1}$. The nonempty opens asserted here follow also from the explicit witnesses in §§4–5. When there is no mixed switch simply use the unrestricted regular columns and slopes.

For precision, ordering the remaining simple eigenvalues is a finite étale cover: locally adjoining the distinct roots of the characteristic polynomial has nonzero Vandermonde Jacobian. Eigenvector scales and lifts have open bundle charts. Thus projection to the base maps of the source-parameter charts just described is smooth and open, also with any extra unrestricted third vectors and velocities. 
We also verify irreducibility of the **ordered** data at generic fixed maps. Quotient $X$ by $O$, obtaining dimension $n$; the residual operator is free except for a rank condition on the image of the $d$-plane $\bar L_e$ under the descended satellite projection, of rank $K_s-1$. This projection is injective on $\bar L_e$ generically, by independence of the full maps for this single source and $d<K_s-1$. The free components into $O$ make an affine factor. Take a hyperplane $H$ containing $\bar L_e$. A generic partially specified operator on $H$ in that rank stratum has no eigenvector. Indeed the satellite kernel has dimension $n-K_s+1\ge d$, disjoint from $\bar L_e$, so the image of $\bar L_e$ may first be taken injectively into that kernel and then perturbed to projected rank $p$ while remaining disjoint from $\bar L_e$. Outside this plane an eigenvector condition at a fixed projective vector and eigenvalue costs $n$ independent equations on free extensions, while the vector and eigenvalue have dimension $n-1$ together.

On this nonempty open the last column prescribes the monic characteristic polynomial bijectively. In detail, if $\lambda$ is a functional with kernel $H$ and $A_0$ is any extension, the forms $\lambda A_0^j$, $0\le j<n$, form a basis: otherwise their common kernel is nonzero and invariant by Cayley–Hamilton, hence contains an eigenvector in $H$. Thus the coefficients of $\lambda\operatorname{adj}(T I-A_0)v$ give invertible linear coordinates on the free last-column change $v$, by the triangular characteristic-polynomial expansion at infinity. The determinant formula for $A_0+v\lambda$ proves the claim. On this chart, ordering simple roots is therefore just choosing the $n$ distinct regular eigenvalues freely, avoiding zero and the exceptional eigenvalues. This gives an irreducible dense open of the ordered data. It is dense on the entire cover because the finite étale projection is open, as are the subsequent bundle charts. The proof is identical if, for a single receiver witness, we require $\operatorname{rank} C_e=p$ before quotient and $x'_e$ independent of that image, replacing $K_s-1$ by $K_s$. This is a subfamily of the desired rank-$p$ family. Different sources have independent vertical variables at fixed quotient maps.

## 3. Local interpolation with a finite set of extra packets

Write $V$ for the primary space of dimension $K=K_g$ or a projection to dimension $K'=K-j$, $0\le j\le J$, and $Z$ for the $\ell_g$-space of remaining third coordinates. We first discuss the free normalized model on the $n$ regular labels. A $d$-plane $W$ of their ones kernel and columns $Y$ give the ordinary and derivative part of (2) with $u$ drawn from $W$ (diagonal completion by an ordinary row). Write $D=YW$ of dimension $d$. We may work with $D$ fixed, since the free model rotates by $\operatorname{GL}(V)$ and all rotations stabilizing $D$ remain available. Here $n\ge K'+d$, $1\le d<K'-1$ and $\ell_g\le n$ by (1).

Put $d'=d_{i-1}\in\{d-1,d,d+1\}$. The extra inputs are:

* $l_{i-1}$ prescribed subspaces of dimension $d'$ each, and one more of dimension $p_{i-1}$ if $p_{i-1}>0$. Each receives also one **free** ordinary vector in the same slot.
* If $p>0$, an outgoing retained packet: a freely selectable $(d-p)$-plane in $D$ and a free ordinary vector in its slot.
* Each of the $l_i$ outgoing full switches has just a free ordinary row, with its own third vector.

A slot means tensoring the whole listed space by one third vector. All these third vectors are free. We claim that for **arbitrary** prescribed inputs of the stated dimensions, the combined rank with regular rows attains the lesser of ambient dimension and the actual row count
$$
 B=n(d+1)+ l_{i-1}(d'+1)+\mathbf1_{p_{i-1}>0}(p_{i-1}+1)
      +\mathbf1_{p>0}(d-p+1)+l_i . \tag{3}
$$

First omit the last ordinary-only list. Use the stabilizer of $D$ to degenerate all the prescribed inputs to one flag. Specifically a generic projection onto $D$ has maximum rank on each fixed input space (choose the complementary section and prescribe the independent classes modulo $D$). Scale its complementary space to zero. Planes of dimension at most $d$ then lie in $D$ and those of dimension $d+1$ contain $D$. Separate generic coordinate flags and a diagonal torus in $D$ and its complement put these limits on common initial coordinate spaces. Openness and undoing invertible stabilizer changes justify using these limits for a lower bound. There is at most one prescribed input of dimension strictly between zero and the common full-input dimension.

If $d'=d-1$, use common packet space $D$ of dimension $d$: complete each full input to $D$ by its free ordinary. The optional shorter incoming input with its ordinary can be a generic $(p_{i-1}+1)$-plane in $D$ by choosing its flag direction and the ordinary vector, and the outgoing retained packet can independently be a generic $(d-p+1)$-plane in $D$.

If $d'=d$ or $d+1$, use common packet space $D^+=D+\langle x\rangle$ of dimension $d+1$. The full inputs of size $d$ are completed by their ordinary, while full inputs of size $d+1$ already equal $D^+$; reserve their additional ordinary rows for a moment. An incoming shorter packet of dimension $p_{i-1}+1$ can be a generic subspace of $D^+$, since its intersection with $D$ has generic dimension $p_{i-1}$ and its ordinary vector may extend that intersection. The outgoing retained packet can likewise be an independently generic $(d-p+1)$-plane there. The incoming smaller flag position may be chosen by rotations in $D$ fixing $D^+$; equivalently rotate all the normalized variables together, since the shorter incoming flag is unique. The choice of $D^+$ itself is immaterial by this same equivariance.

There are at most $\ell_g$ packet slots by (1). For any subset of them, using the whole common space in those slots gives exact rank with the regular rows by G62-R (for $D$) or the companion's equation (6) (for $D^+$). These finitely many tests hold simultaneously. Hence independently generic subspaces of the indicated dimensions give the expected rank as well. One justification is the linear independent-representatives lemma in the quotient by regular rows: replace each slot space by as many copies as required. Every sublist spans at least its length when the total demand fits, since every subset of whole slots has rank the smaller of its full size and the remaining capacity. In excess, trim to the capacity first. The lemma follows by solving any nonempty proper tight sublist first and passing to its quotient, or, when none is tight, picking any nonzero representative and quotienting by it.

When $d'=d+1$, restore the extra ordinary vectors on full incoming slots. For a subset of $t$ such slots add for comparison their whole $V$-spaces tensored with their third vectors. Projecting away those $t$ third directions gives the same test at $\ell_g-t$ without those full inputs. The proof above still applies (length zero is trivial), since all other packet third marks remain independently free. Consequently the comparison rank is the lesser of ambient dimension and the previous row count increased by $t(K'-(d+1))$. This is enough for the independent-representatives lemma on the extra ordinary rows since $K'-(d+1)\ge1$. Finally arbitrary decomposable vectors, with both factors free, increase rank one at a time up to saturation, so the last ordinary-only list is included. This proves (3), including its version in any of the indicated projected dimensions. All statements are minor opens; it was enough to realize special flag positions **before undoing** the invertible changes.

## 4. Realizing the primary model with the mixed incidence

For a single primary test at source $i$ specialize the full quotient maps restricted to $U$ to have a common first row $\gamma$, with remaining rows independent together with it, of combined kernel $W_0$ of dimension $d$. Require $(\pi_g,\pi_s,\gamma)$ onto and both $\pi_g,\pi_s$ injective on $W_0$. This is possible by (1), choosing restrictions first and extending; keep these maps fixed. Put $D_0=\pi_g W_0$. On $n$ regular labels take a normalized $d$-plane $W$ supported there in the ones kernel and free regular primary columns subject to $YW=D_0$ and $(Y,\mathbf1)$ onto. The exceptional primary columns $Y_j$ are free. We claim these parameters on a dense open, with any generic prescribed $(d-p)$-plane $H_0\subset W$ when needed, can be lifted to a basis $\Psi$ satisfying
$$
 \pi_g\Psi=Y,\qquad \gamma\Psi=\mathbf1,\qquad \Psi W=W_0,\qquad
 \pi_s\Psi e_j=0\quad(j\in I),\qquad
 \ker T_e=H_0\ \text{in normalized coordinates if }p>0 .
 \tag{4}
$$
Here $e_j$ is a coordinate vector. Indeed in the common-row model the combined proportionality kernel at each evaluation is identified with $W_0$ after subtracting a multiple of $u_j$, since $\gamma(u_j)=1$. Thus (4) gives precisely the stated regular model. At $e$, with $v_e=t_e$ and $t_e\to\infty$, the retained genuine derivative rows converge to $YH_0$ by (2), while all regular tests ignore that label by the support of $W$. The mixed label's ordinary vector $Y_e$ stays free. These limits prove nonzero minors for some finite slopes; one need not lift the limiting infinite slope itself.

Here are the lift details. Prescribe $\Psi w=(\pi_g|_{W_0})^{-1}Yw$ on $W$. When $p>0$, write $W_1=D_e W$; otherwise omit $W_1$. The subspaces $W,W_1,\langle e_j:j\in I\rangle$ are in direct sum on a nonempty open: use independent sum-zero two-coordinate supports for the basis vectors of $W$ with distinct slopes. Also $Y$ may be chosen injective on $W_1+\langle e_j:j\in I\rangle$, by $d+r\le K$, since its values there are free given the values on $W$. The relevant normalized family is irreducible: over the choices of $W$ and an isomorphism $W\to D_0$, the remaining columns extend affinely, followed by rank opens; $H_0$ adds only a Grassmannian. The surjectivity of $(Y,\mathbf1)$ on the regular columns is compatible by generic extension.

Specify $Y_s=\pi_s\Psi$ on the indicated direct sum by the predetermined values on $W$, zero on exceptional columns, and on $W_1$ by any small map of rank $p$ with kernel $D_e H_0$ and image independent of $x'_e$. Then the joint $(Y,Y_s,\mathbf1)$ is injective on that sum: at zero map on $W_1$ this follows from the injectivity of $\pi_s|_{W_0}$ and the stated $Y$ injectivity, and persists. Extend $Y_s$ freely elsewhere so the joint map is onto: on $\ker(Y,\mathbf1)$ the already prescribed part is injective and the domain dimension is at least $K_s$ by (1). Lift the joint map to an isomorphism $\Psi$ intertwining it with $(\pi_g,\pi_s,\gamma)$ and taking $W$ to the prescribed $W_0$. This follows by matching kernel bases and complementary lifts, using the already prescribed map on $W$, which is injective also after joint projection. This proves (4), including $L_e\cap O=0$. The same construction omitting the mixed constraints works when $p=0$.

The projected version for a fixed generic $j$-plane $G\subset V_g$, $0\le j\le J$, follows because $G\cap D_0=0$. On $V_g/G$ we have the same freedom with $D_0$ replaced by its projected plane. Any such generic projected $Y$ lifts to $Y$ with $YW=D_0$: lift uniquely on $W$ via $D_0$, then freely, imposing $(Y,\mathbf1)$ onto by choosing the missing $j$ components on the kernel of the projected pair. The latter kernel is disjoint from $W$ and has dimension at least $j$. Thus each projected test holds on the required dense open of the normalized family. These opens meet the lift conditions; in particular one does not need the direct-sum witness itself to be a polynomial-bin witness.

We now justify the quantifiers needed for arbitrary actual incoming data. Fix the projection dimension $j$. Let the base consist of the quotient maps, restricted to the surjectivity opens for $\pi_g,\pi_s$, and the $j$-plane $G$ (zero at $j=0$). Over it take the product of the Grassmannians of incoming subspaces of the specified dimensions **in the quotient** $V_g/G$. On the source charts of §2, with additional free third variables and incoming ordinary variables, the desired rank test is open. Its projection to that Grassmannian product over the base is open by the smooth open charts of §2, including the rank-$p$ incidence. The closed complement projects to a closed subset of the base because the Grassmannian product is projective over it. By §§3–4 one fixed common-row point and a generic $G$ avoid this closed projection. Consequently for generic fixed maps and generic $G$ the rank test works for **every** incoming list of those dimensions in $V_g/G$. At $j=0$ no extra generic $G$ is required. These conclusions concern the existence of a nonempty open of primary vertical parameters for that list. We have not imposed the common-row witness at several sources simultaneously.

## 5. Supplying the ordinary background and actual incoming subspaces

Fix one target $g$ on the generic quotient maps from §4. The remaining third vectors at this target project freely and independently because only its own and full-incoming labels have been removed. Its primary source $i$ and incoming switched source $i-1$ are both exterior since $q\le a-3$. At the incoming source (whose satellite is now $g$), for this one witness require $\operatorname{rank} C_e=p_{i-1}$ before quotient if mixed; choose the restored ordinary $x'_e$ independently off this image. This is allowed by §2. The same ordinary freedom holds for every full switch there using the open of rank $d_{i-1}$ for $C_j$. Thus the prescribed incoming subspaces in §3 are the actual images of $C_j$, and the restored ordinary vectors can be chosen freely after those images.

Call the remaining ordinary labels at $g$ the **background**. These are the regular labels of source $i-1$ and all labels of any other exterior source apart from $i,i-1$. Their leading middle projections will be denoted $b_u$. For every subset of $j\le J$ of these labels, we need its span $G$ of dimension $j$ in the generic base open of §4, and each incoming image disjoint from $G$. We verify that these are simultaneous nonempty open conditions, rather than assuming independence between ordinary and derivative data.

At the incoming source, abbreviate its own parameters again by $n,d,r,p$ in this paragraph. Use a common-row witness for its full maps with kernel $W_0$ and $\pi_s$ injective on $W_0$, $(\pi_s,\gamma)$ onto. Here $s$ is the fixed target being tested. Take $W$ supported on regular labels in the ones kernel, avoiding the specified background subset of this source. To test one incoming image at exceptional label $j_*$, include also the mixed label $e$ if present. We can take $W$ and the one or two indicated spaces $D_{j_*}W,D_eW$ in direct sum (count repeated indices once) and independent of the specified coordinate subset. Indeed $n\ge3d+J+1$; give every basis vector of $W$ a disjoint support of three regular labels there, with all entries nonzero and sum zero. The three functions $1,(t-t_{j_*})^{-1},(t-t_e)^{-1}$ are independent on three distinct nodes away from distinct poles, by clearing denominators. The one-pole case is immediate. Specify $Y_s=\pi_s\Psi$ to vanish at exceptional columns, to take $W$ isomorphically to $\pi_s W_0$, and to be arbitrary on the specified background columns. On $D_e W$ prescribe an image of rank $p$ if mixed, and on $D_{j_*}W$ an image of rank $d$ if that label is a full switch. These images can be chosen disjoint from the specified background span by (1). The pair $(Y_s,\mathbf1)$ can be made onto: the exceptional zero column gives the last direction, and we may complete the $d$ dimensions already specified on $W$ using the regular columns outside the other prescribed subspaces. Explicitly $n-3d-J+d=n-2d-J$ need not reach $K_s$, but together with the full-switch image it suffices since $n-d-J\ge K_s$ by (1); take the two $d$-images to span $\min(2d,K_s)$ dimensions. If the only image tested is mixed, just two $d$-blocks were prescribed and $n-d-J\ge K_s$ suffices directly. In the absence of exceptional labels use free full-rank extensions of the regular columns with the ones row.

The pair now lifts to a basis by matching $(Y_s,\mathbf1)$ to $(\pi_s,\gamma)$ and taking $W$ to $W_0$, exactly as for a single map in §4. In particular we have $\operatorname{rank} C_e=p$ on the mixed subfamily. The same argument omitting any unneeded image shows dominance of the specified small lists of projected regular columns. To be explicit about generic base maps: for the transversality minor, the open projection of §2 transfers its single witness to generic maps. For the small list itself, at the fixed common-row maps we may assign its entries arbitrarily in a nonempty open, so the differential to its list space is onto at a point in that fibre (generic rank in characteristic zero). The source charts are smooth over the base there. The joint differential to maps and list is therefore onto, giving dominance and hence a generic list at generic fixed maps. Irreducibility of the ordered data of §2 in the mixed subfamily allows all finitely many such subset and single-image tests together.

At an exterior source whose role is ordinary only, use the lift of §4 with $\pi_g$ there replaced by projection to this ordinary target, distinct from its full and satellite maps. Any prescribed at most $J$ of its columns can vary generically at fixed common-row maps. For the regular prescribed ones choose $W$ and $D_eW$ supported away from these columns, possible by $n\ge3d+J+1$; the exceptional columns are already free. The prescribed columns vary freely on an open compatible with the injectivity and surjectivity requirements of the lift. The same differential argument passes this freedom to generic fixed maps, and §2 gives simultaneous tests. Since distinct sources at fixed maps have separate vertical parameters, the union of small lists from these ordinary sources and the incoming source is generic as a list whenever its size is at most $J$. Transversality of each incoming image to this union follows from the single-source test and the independently generic other lists; their combined dimensions fit by (1). This proves all claimed background conditions. It does not state that a whole background basis is independent of the incoming planes.

## 6. Completion by a linear Hall argument

At $g$ let $S_0$ be the span tested in §3, with its actual incoming data, and let $N$ be the number of background labels. After fixing generic background data as in §5, choose the primary variables, free restored ordinary vectors at incoming switches, and their relevant third vectors. The full and projected tests of §4 can all be met simultaneously. Indeed each indicated background span $G$ is generic in the required base and the incoming planes project with their original dimensions. The remaining choices are an irreducible family at generic maps by §2. Hence
$$
 \dim S_0=\min(B,K\ell_g),\qquad
 \dim(S_0+G\otimes Z)=\min(K\ell_g,B+j\ell_g)
 \tag{5}
$$
for each such span of $j\le J$ background columns. Their own third vectors have not been used in these tests: although their middle columns can enter the normalization, the incoming derivative evaluations use only the switched labels' third vectors.

In the cokernel of $S_0$, every subset of $j\le J$ background spaces $b_u\otimes Z$ therefore spans at least the smaller of $j$ and the remaining codimension. The same holds for larger subsets since $J\ell_g\ge K\ell_g-n_i(d_i+1)\ge K\ell_g-B$. By the independent-representatives lemma the actual background rows $b_u\otimes z_u$ with generic free third factors give total rank $\min(K\ell_g,B+N)$. Finally
$$
 B+N=\left(R-\sum_{j=g-q}^{g}M_j\right)+M_i d_i-y_g+y_{g-1}
    =\left(R-\sum_{j=g-q}^{g}M_j\right)+w_g\ge K_g\ell_g .
$$
This uses every true exceptional derivative either at its satellite or on the kernel at its primary and never both.

For each target this proved nonvanishing on the same genuine parameter family of §2. The stronger incoming subfamily was used only as a witness inside it. At generic fixed quotient maps the ordered families are irreducible and the choices of different sources independent, so all target rank opens, the full pivot opens, and the switched source ranks can be imposed simultaneously. In the limiting system their supports are really separated, as proved in §2. Undo the ordered limits and restore the radial directions. A full $abc$ minor of the actual integer-coefficient tangent matrix is nonzero, of degree at most $2abc$, giving the stated integer-grid witness by coordinatewise interpolation.

**O.** The gates (1) and the limiting exclusions in (0) are genuine scope restrictions. No claim is made here about every near-integer ratio, $q=1$, every small dimension, a Lean verification or external acceptance.
