# Dual omission packets with a freely divisible last label

**M.** In the strict long-third branch $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2<c$, $R=\lceil abc/(L+c)\rceil$, $E=ab-R$, write
$$
 \delta=E-L>0,\quad P=R-c,\quad m=E-b=\delta+a-2.
$$
This manuscript proves H3 (actual full tangent rank and integer witness) under the explicit gate (2) below. In particular, for **every fixed $a\ge4$ and every sequence $b\to\infty,\ \delta\to\infty,\ \limsup a\delta/E<1$**, it holds eventually. Thus it covers each fixed-$a$ interior ray $a-2<c/b<a-1$ away from the endpoints. There is no denominator, parity or critical slack assumption. A one-label packet of $\delta$ **missing** dual directions can be split at any integer, including in perfect budgets. These are not fictitious independent derivative rows.

Use G67-V/S §2 (2026-12-16/affine-fiber-and-split-global-ranks/SPLIT_GLOBAL.md) for the initial radial reduction, G49A (2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §1) and G62-R (2026-12-15/sheared-multislot-no-cut-gates/PROOF.md §1) for unaugmented and one-slot augmented singleton rank. Paths are in Friedland/Workstreams/RECT-H3 at d6821a71cef472c5a9c4ca1e2e92311cf0ad2d69. We work over $\mathbf C$.

## 1. Parameters and the scalar plan

Take the $a$ owners cyclically and assign positive integers $K_j$ summing to $E$; $M_j=b-K_j$ are positive and sum to $R$. We use balanced $K_j$ (difference at most one) in the asymptotic corollary. For source $h$ put $g=h+1,\ s=h+2$ (primary, satellite), and let $F$ be all indices other than $h,g,s$. Thus the associated directed **target** edge is $g\to s$.

We have $P\ge1$ by $L+c<ab$, and $EP-R\delta=RL-cE\ge0$. Choose nonnegative integers $w_g\le K_gP$ rounding $K_gR\delta/E$ to floor or ceiling with sum $R\delta$. This is possible by rounding up the required number of nonintegral entries. Solve
$$
 w_g=\delta M_{g-1}-y_g+y_{g-1}
 \tag{1}
$$
for integers $y_g$ with minimum zero (take cyclic partial sums and translate). All $y_g\ge0$, and the nonzero edges are acyclic. Other nonnegative integer $w_g,y_g$ satisfying these capacities, (1) and minimum zero work as well.

For source $h$ write $y_g=l\delta+p$ with $0\le p<\delta$. Designate $l$ exceptional labels as *full switches* of their deficit to $s$; if $p>0$ designate one more exceptional label as a *mixed switch*. Write $r=l+\mathbf 1_{p>0}$, $M=M_h$, $n=M-r$, $K=K_g$, $d=K-1-\delta$. The remaining $n$ labels are regular. Our gates at each source are
$$
 \boxed{\quad K\ge\delta+2,\qquad
 n\ge\max\{P,\ \max(K,K_s)+d\},\qquad
 \lceil y_{g-1}/\delta\rceil+\mathbf 1_{p>0}\le P.\quad} \tag{2}
$$
These imply $d\ge1$, $d<K-1$. By (1),
$$
 n\delta+\mathbf 1_{p>0}(\delta-p)+y_{g-1}=w_g\le KP. \tag{3}
$$

For balanced counts, $|M_{g-1}-R/a|\le1$ and $R/E\le a-1$ since $E>b$. Thus $|\delta M_{g-1}-w_g|\le a\delta+1$ and $r\le a(a+1)$ by partial sums. Put $\bar K=E/a,\ z=\delta/\bar K,\ \rho=R/E=a-1-z-(a-2)/\bar K$. Then $K_j=\bar K+O(1)$, $n=\rho\bar K+O_a(1)$, $P=\rho\delta+O_a(1)$ since $RL-cE<L+c<ab$. As $b,\delta\to\infty$ and $\limsup z<1$ we have $K-\delta\to\infty,\ n-P\to\infty,\ P\to\infty$, and $n-\max(K,K_s)-d=(a-3)\bar K+O_a(1)$. Thus (2) holds. For fixed $a$, $z=a-1-c/b+O_a(1/b)$ since $R=abc/(L+c)+O(1)$.

## 2. Genuine rows and the switches

Choose generic quotient maps $P_j:\mathbf C^b\to V_j$ of dimension $K_j$ with kernels $U_j$. Use bases $y_i$ of $U=U_h$ indexed by source $h$ labels (suppress $h$ in local notation); write $\Psi:\mathbf C^M\to U$ for this isomorphism, and $\pi_j=P_j|U$. Let $J$ be the $r$ exceptional indices. Impose $y_e\in\ker\pi_g$ for $e\in J$; this is a nonempty basis open over generic quotient maps since $M-K\ge r$. Use at these labels the actual middle vectors $y_e+\epsilon^3 y'_e$ with $y'_e\in U$ free, and write $x'_e=\pi_g y'_e$. All other middle vectors are unchanged. The own middle spans remain $U_j$. All these data form an irreducible family: linear bundles over full-rank charts followed by basis opens.

At fixed nonzero $\epsilon$ first take the radial limit of G67 §2 with first factors $e_h+\lambda v_i$, quotienting by the independent $R$ first-middle directions with arbitrary third factor. In $V=\bigoplus_j V_j$ (dimension $E$), each label $i$ has the full own $V_h$, ordinary directions $P_j y_i$ separately at every $j\ne h$ and the genuine differences with components $(v_{kj}-v_{ij})P_j y_k$ for each $k\ne i$, all tensored with its same arbitrary third vector $z_i$. The perturbed $y$'s are used until the limit. Choose distinct generic slopes $t_i$ and
$$
 v_{if}=t_i\ (f\in F),\qquad v_{is}=\epsilon t_i,\qquad
 v_{ig}=
 \begin{cases}
 \epsilon^2 v_i^0 & i\notin J,\\
 \epsilon^{1/2} & i\text{ full switch},\\
 \epsilon & i\text{ mixed switch}.
 \end{cases}
$$
Here the $v_i^0$ are free. At an exceptional evaluation divide its $g$ ordinary row by $\epsilon^3$ to recover $x'_e$.

First divide the differences by $t_k-t_i$ and eliminate all $F$ components modulo their own ordinary rows. At leading order the residual coefficient space is
$$
 A_i=\{x\in U:\ \pi_f x\in\langle\pi_f y_i\rangle\ \forall f\in F\}/\langle y_i\rangle.
$$
Use the representative omitting coordinate $i$ in $\Psi$; the coefficient on difference $k$ after slope division is the $k$th entry of $\Psi^{-1}x$. The $s$ component modulo its ordinary is $\epsilon S_i x$ with $S_i=\pi_s\bmod\langle\pi_s y_i\rangle$. The stack $(\pi_j)_{j\in F\cup\{s\}}$ need not be onto. Instead the full pivot ranks can be checked for one source by taking all such maps to have one common first row $\gamma$ on $U$, nonzero at every basis vector, and their remaining rows independent together with $\gamma$. Their number including $\gamma$ once is $M-d$: in the proportionality equations all proportionality constants then agree, and subtracting the corresponding multiple of $y_i$ gives the common kernel. Thus on a nonempty open $\dim A_i=K+K_s-2-\delta$, $S_i$ is onto the $(K_s-1)$-space and $\dim\ker S_i=d$. These open facts allow regular bases for elimination also at the leading order. Nonvanishing of ordinary images is generic on the column restrictions, since for a single source its other quotient maps are unrestricted. All single-source witnesses below test opens on this same family, not globally imposed normalizations.

At **regular** $i$ eliminate $s$ after $F$, obtaining the full $s$ directions in the limit; its pivot rows have $g$ terms $O(\epsilon^2)$ before division by $\epsilon$. At $k\in J$ the $g$ columns are $O(\epsilon^3)$ even with order-one velocities. On $\ker S_i$, divide by $\epsilon^2$. The surviving $g$ rows are the ordinary $Y_i$ and
$$
 \sum_{k\notin J,\ k\ne i}
 (\Psi^{-1}x)_k\,\frac{v_k^0-v_i^0}{t_k-t_i}\,Y_k,\qquad
 Y=\pi_g\Psi,\quad x\in\ker S_i,
 \tag{4}
$$
modulo the ordinary at $i$. These give $K-\delta=d+1$ directions generically (see §4). Their annihilator inside $V_g^*$ is denoted $B_i$, of dimension $\delta$.

For **exceptional** $e$ put
$$
 D_e=\operatorname{diag}\big((t_k-t_e)^{-1}:k\ne e;\ 0\text{ at }e\big),
 \qquad T_e=Y D_e\Psi^{-1}\bmod\langle x'_e\rangle
$$
on $A_e$; it is independent of the representative. After the $F$ pivots the leading pair at a mixed switch, divided by $\epsilon$, is $(-T_e,S_e)$ in the $g,s$ quotients by their ordinary rows. The columns at every exceptional $k$ vanish in $Y$, so there is no interference from other switches. At a full switch the components have respective scales $\epsilon^{1/2},\epsilon$ with the same leading pair: the $g$ residual beyond its indicated leading term is $O(\epsilon^2)$ from regular velocities, and all exceptional $g$ columns are $O(\epsilon^3)$. Thus divide the $g$ pivots by $\epsilon^{1/2}$ and their leading-kernel rows by $\epsilon$ to recover the remaining $s$ rows. Write
$$
 B_e=\operatorname{ann}_{V_g^*}\big(\langle x'_e\rangle+Y D_e\Psi^{-1}(\ker S_e)\big).
$$
Generically $\dim B_e=\delta$, and for $b_0\in B_e$ the equation
$$
 (C_e b_0)\,S_e=b_0 T_e
 \tag{5}
$$
defines uniquely $C_e b_0\in V_s^*$ vanishing on $\pi_s y_e$. In (5) we identify a functional on the quotient with its pullback. Thus the mixed missing plane in $V^*$ is the graph $(b_0,C_e b_0)$. At a full switch the limiting missing plane is $(0,C_e B_e)$: the generic $C_e$ is injective, equivalently $T_e$ is onto, so take full $g$ pivots before extracting the $s$ rows from their kernel.

Here is the precise single-label rank check. In the common-row witness, take the common kernel of the $F$ stack alone to have dimension $d+K_s-1$, containing the combined kernel of dimension $d$; both can be prescribed inside the regular columns in the ones kernel by $n\ge d+K_s$, with $\gamma$ the ones row. The maps with these kernels are obtained by distributing an extending basis of annihilating rows. Because the regular $Y$ columns are unrestricted for this single source and $D_e$ is invertible on those coordinates, the map $T_e$ onto the $(K-1)$-dimensional ordinary quotient is surjective on the first kernel and injective on the second, generically: $d+K_s-1\ge K-1$, $d\le K-1$. This proves the asserted ranks and injectivity at all exceptional labels by open intersection. The regular single-label rank follows likewise with $v_i^0=t_i$. All tests are on the same irreducible raw family; the common-row witness is only for the individual tests, not simultaneous across sources.

## 3. Extending the sheared singleton test by one ordinary diagnostic

Use $n$ regular labels, dimension $K$, derivative count $1\le d<K-1$, $n\ge K+d$, and ordinary-plus-divided-difference span $S$ at third length $\ell\le n$ as in G62-R. Let $W'$ be the normalized $d$-plane in the ones kernel, $D=Y W'$, $x$ an additional free middle vector, and $U'$ a prescribed $j$-plane in the third factor, $0\le j\le\ell$. We claim
$$
 \dim\big(S+(D+\langle x\rangle)\otimes U'\big)
    =\min\{(n+j)(d+1),K\ell\}
 \tag{6}
$$
generically. The added vector is an analytic diagnostic at this stage, not an assumed extra tangent vector.

For $j=0$ use G49A. For $j>0$ apply the construction of G62-R §§2–4 with $M=n,\ h=j$, but give **every** bin, including the ordinary one if used, length $n+j$ (last possibly truncated at ambient length). Here are the details of the modification. The balanced degree lists $e_i,e_i^+$ have sums $n,n+j$; let $J'$ mark the $j$ increased degrees. With the weighted shift $P_0$ of G62-R and $H_\eta=I+P_0\operatorname{diag}(\rho_i T^{e_i})$, $\rho_i=\eta^{-1}$ on $J'$ and $1$ elsewhere, the $n$ simple-root evaluations in a width-$w$ bin mean precisely $F=H_\eta G$, $\deg G_i<w-e_i$. Pairing the highest coefficient $F_{w-1}$ with the $j$ dual coordinate vectors corresponding to $P_0 e_i^{\rm basis}$ for $i\in J'$ imposes the new bounds $\deg G_i<w-e_i^+$, exactly as in G62-R. This works in the ordinary bin as well because we are free to take $x$ equal to its leading middle coefficient vector. Use the same shear $X_{\rm out}=F_{w-1}+\eta F_{w-2}$ at a linked outgoing cut; all complete linked bins have width at least two. In the limit it reads the virtual leading output for the $e_i^+$ list, and the constant coefficient gives the incoming vector. Thus the complete and truncated **derivative** cut inductions of G62-R §3 now apply to every bin, including the final ordinary one, with no change of degree profile. For a final open cut one may use the same shear to bound nullity by the uncovered tail cells. They give the bound $\max(0,K\ell-(n+j)(d+1))$ on kernel dimension. As there, the linkage matrices on bounded-degree $G$ coefficients are regular at the limit, so the same rank lower bound holds for some nonzero $\eta$.

In the genuine interpolation of G62-R §4 put the ordinary coefficient block first and the derivative blocks in decreasing width; total incidence remains at most $K+d$, including a dummy ordinary position if derivatives already suffice. The ordinary block is expressed in the monic interpolation basis; all later coefficients tend to zero at the subsequent coefficient-scaling limit. Hence the ordinary vector polynomial in the limit is the prescribed one, and we may prescribe $x$ independently to be its highest coefficient. Derivative leading diagnostics are $Yw$ for the corresponding endpoint-extraction vectors, exactly as before. Thus every added test used above belongs to the displayed auxiliary space. Perturb to the generic full-rank conditions on $Y,W',D,x$ after the minor witness. The original upper bound gives (6). This argument uses the cited finite-module construction, not genericity of independent polynomial bins.

## 4. Primary rank against *arbitrary* incoming packets at fixed maps

Let the Gale space be $G=\mathbf C^P$. For a list of label-wise missing planes $B_i\subset V_g^*$ of dimension $\delta$ and generic $\omega_i\in G$, the rank of their sum map means the column rank of $(B_i\otimes\omega_i)_i$. For $N\ge P$ such labels, its nullity is the codimension of the span of $B_i^\perp\otimes z_i$ in $V_g\otimes\mathbf C^{N-P}$ for the corresponding Gale-dual $z_i$. Indeed a tuple of covectors in the kernel is uniquely $(X z_i)_i$, using a matrix with rows spanning the kernel of the $\omega$ matrix for the columns $z_i$. Its conditions are $Xz_i\in B_i$. Generic matrices pass to generic complementary subspaces; all tests are invariant under common base changes of the Gale coordinates. This includes $N=P$.

Fix one source $h$ with regular primary $g$ and generic **fixed** quotient maps. Supply as input any list of $j_0$ full $\delta$-planes in $V_g^*$, optionally one more plane of dimension $u$ with $0<u<\delta$. Use prescribed linearly independent Gale vectors for these incoming labels. Let $j_1$ be their number and $t_0=j_0\delta+u$, taking $u=0$ if absent. Allow also the source's own outgoing mixed label when present, with freely chosen Gale vector. Assume $j_1+\mathbf1_{p>0}\le P$. We assert the following rank opens simultaneously, with the regular Gale vectors free:
$$
\begin{array}{ll}
 \text{regular plus incoming:}& \min(n\delta+t_0,KP),\\
 \text{also including the outgoing mixed plane }B_e\text{ if present:}
     &\min(n\delta+t_0+\delta,KP).
\end{array} \tag{7}
$$
The mixed entry here is only its **primary projection**. The generic maps can be chosen once for every input list of these dimensions, not separately after inspecting that list.

### 4.1. A fixed common-row fibre

For this one source specialize $\pi_f,\pi_s$ to have a common first row $\gamma$ on $U$ as in §2. Let the combined kernel be $W_0$ of dimension $d$, and require $(\pi_g,\gamma)$ surjective and $\pi_g$ injective on $W_0$. Such maps exist by choosing these restrictions first; put $D_0=\pi_g W_0$. At these fixed maps we may realize arbitrary normalized $n$ regular columns $Y$, zero columns at $J$, and a plane $W'$ supported in the regular ones kernel, subject to
$$
 (Y,\mathbf1)\text{ onto},\qquad Y W'=D_0 .
$$
Here $Y$ is extended by the zero columns when necessary. Indeed there is a basis isomorphism $\Psi$ with $(\pi_g,\gamma)\Psi=(Y,\mathbf1)$ and $\Psi W'=W_0$: the two maps are onto, their restrictions to the planes are injective with equal images, and one matches bases of the kernels, designated planes and lifts of the remaining target basis. The exceptional assignments hold automatically. Thus (4) is the actual normalized G49A model with these regular parameters; the missing ordinary diagonal is harmless. The unconditioned rank witness in §3 can be transported here: after perturbing to the stated surjectivity and injection opens, rotate its $D$ to $D_0$. All rotations preserving $D_0$ are still available in this one fibre by the same matching.

First take all full incoming planes equal to a plane $Y_*\subset D_0^\perp$ of dimension $\delta$; thus $Y_*^\perp=D_0+\langle x\rangle$ for some $x$. If there is an outgoing mixed label $e$, we may likewise give its $B_e$ this value **in the limit** by taking $t_e\to\infty$ and $x'_e=x$. Indeed $-t_e Y D_e W'\to Y W'=D_0$ on the regular support. The regular rows are unaffected. For checking a primary rank involving $B_e$ only the injectivity on $\ker S_e$ is needed; full ranks for the other satellite maps will be imposed by separate open intersection.

For any number $j$ of these equal full additional planes at distinct labels, $j\le P$, apply the duality above at $N=n+j$, $\ell=n+j-P$. If $\ell=0$ independence is immediate. Otherwise $j\le\ell\le n$ since $P\le n$ and $j\le P$. The $j$ additional third vectors span a $j$-plane generically. By (6) the primal rank is $\min((n+j)(d+1),K\ell)$, giving exactly $\min((n+j)\delta,KP)$ on the dual side. Any finite collection of these tests holds generically together in the free normalized parameters, using the same $x$. Rotating the flag $(D,D+\langle x\rangle)$ to $(D_0,Y_*^\perp)$ is legitimate before matching.

For an additional partial plane of dimension $u$, take it inside $Y_*$. The two tests with that label absent and full imply the corresponding test for a generic $u$-plane there: a generic restriction of a linear map of rank $v$ to dimension $u$ has rank $\min(u,v)$. Apply this both with and without the outgoing mixed label. The stabilizer of the flag $Y_*\subset D_0^\perp$ in the dual acts transitively on such $u$-planes, so we may prescribe any one of them. This argument supplies a nonzero minor at the limiting mixed plane, hence at a permitted finite slope.

### 4.2. Arbitrary incoming spaces

On $V_g^*$ let $N=D_0^\perp$, of dimension $\delta+1$. Its stabilizer is the dual of the available stabilizer of $D_0$. Any finite list of incoming planes of dimensions at most $\delta$ can be degenerated by this stabilizer to a common coordinate flag in $N$. First choose a complement to $N$ so projection to $N$ is injective on each plane. This is possible: on any one plane the part already in $N$ is fixed, and the images of the remaining independent classes modulo $N$ can be prescribed arbitrarily by changing the complementary section. The finitely many resulting nonempty opens meet. Scale the complement to zero. Then in $N$ choose a basis so every projected plane has nonzero first Plücker coordinate at its dimension, and scale successive coordinates by strictly increasing powers of a parameter. The limits are the initial coordinate subspaces. Each step uses invertible stabilizer elements off the limit. By the preceding flag test, openness, and undoing the rotations on the regular data, (7) holds for the original arbitrary list. We may prescribe any independent incoming Gale tuple by a common $\operatorname{GL}(G)$ change: independence is itself open, and the other vectors are free.

### 4.3. Why generic fixed maps work for every input

For clarity, this quantifier need not be inferred from pointwise open intersections. Consider the base of quotient maps, on the open where $\pi_g$ is onto for this source, times the product of the incoming Grassmannians. Fix the incoming Gale tuple to the first coordinate vectors by the preceding symmetry. The source variables (bases with exceptional columns in $\ker\pi_g$, lifts, regular and outgoing Gale vectors, slopes and velocities) vary in an open subset of a vector bundle over this base before rank tests. Impose the pivot charts defining (4), the mixed primary plane when used, and (7); these are open conditions. In particular one does not require simultaneous generic stack ranks at the common-row witness. The image of this open in the base is open, by local bundle charts and openness of projection from a product with affine space (or the nonvanishing of some coefficient of a minor). Its closed complement projects to a closed set of quotient maps since the Grassmannians are projective. The common-row fibre just proved misses that closed projection entirely. Thus generic quotient maps work **for every fixed incoming list**, with the choice of vertical variables allowed to depend on the list. Intersect over the finitely many input dimensions and sources. At those generic maps all additional single-source rank opens from §2 hold on a nonempty open in the same irreducible vertical fibre, so they may be imposed together with (7) for each given list.

## 5. Sequential assembly; no independence assumption on a prior residual

Use the duality of §4 now with $N=R$, $V=\bigoplus V_j$, $P=R-c$. In the missing-plane matrix every regular label is supported on its primary, every full switch only on its satellite, and each mixed label on its primary and satellite with **the same** Gale vector and graph (5). Injectivity of this matrix is the desired spanning criterion.

Cut the target cycle at a zero $y_g$ and proceed along the path. At each target, solve the zero-sum equations for all columns involving processed rows. The only possible freedom carried forward, apart from untouched future labels, is an arbitrary tuple at its outgoing full switches, and a subspace of the outgoing mixed label of dimension at most $p$. Earlier coefficients are uniquely determined by that mixed coefficient. Initially there is no incoming tuple. To prove the induction, at $g$ the preceding full switches supply full $\delta$-planes at their individual labels, and any carried mixed subspace supplies its injective image under (5), of dimension $u$ at most the preceding remainder. Hence the total incoming dimension $t_0$ is at most $y_{g-1}$. Their Gale vectors may be taken independent: a mixed one has already been chosen nonzero, and the full switches have not affected previous equations and can be chosen freely. By (2) their number, including the possible new outgoing mixed label, is at most $P$.

Now the source of this primary can be chosen using (7). Its basis and slope data have not been used at any earlier target except for the fixed quotient maps. By (3) the regular-plus-incoming columns are independent. If no mixed label leaves, the processed coefficients are all forced to vanish. If one leaves, the space of its coefficients compatible with this target has dimension
$$
 \max(0,n\delta+t_0+\delta-KP)\le p,
$$
and each such choice determines all regular and incoming coefficients uniquely. By injectivity of $C_e$ this gives exactly a subspace at the next target, with no generic-position assertion about it. The outgoing full switches are free since they occur only at the next target. This proves the induction. At the path end there is no outgoing switch, so the full missing-plane matrix is injective. All choices used actual open rank tests. One may perturb the Gale matrix to full row rank after obtaining this nonzero minor.

Returning through the Gale duality and the two ordered perturbations, and restoring the $R$ independent radial directions with arbitrary third factor, gives actual tangent rank $abc$. A full minor of the raw integer-coefficient tangent matrix is nonzero of total degree at most $2abc$; coordinatewise interpolation on the prescribed grid yields the official H3 witness. No finite test was used.

**O.** These gates do not yet treat general $\delta\ge\min K_j-1$, or every small width. No claim of unrestricted H3, Lean verification or external acceptance.
