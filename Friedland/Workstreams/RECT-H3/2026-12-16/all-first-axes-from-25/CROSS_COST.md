# Cross losses from the entire flag and a partially direct sum

**M.** Keep the strict rectangular H3 genuine-defect setup of HIGHER §1 and THIRD §3 with $c>L$, $E>L$, $r\ge2L$, $3\le k\le a$, $b>2k-2$. Let $V$ be the $E$-dimensional quotient by the $r$ generic pair marks; $T_i$ are the projected pair tangents, $K_i=T_i^\perp$. For the moving contact space write
$$
 S=\sum_i J_i,\quad H=\dim S,\quad Z=S^\perp,\quad
 p=p_Z=E-H,\quad g=\dim(Z\cap K_i)>0,\quad w=p-g,\quad
 B=L-w=m+j=\dim(S\cap T_i).
$$
Here $p$ is **not** the dimension of the Gale support. Write
$$
 C_*=\max(0,1+rw-cp),\qquad
 t=\min\{s\in[1,a]\cap\mathbb Z:s(L-s+1)\ge E\}.
$$
Then $2\le t\le a$ since $E\le ab-2L\le a(b-1)$. Keep all genuine inequalities of THIRD §3 at their stated gates. We do not assume independence of arbitrary contact spaces or genericity of the moving quotient $V/S$.

References under Friedland/Workstreams/RECT-H3/2026-12-16, frozen at 1660eff1a996e3ec08a68beabc19a621409667b0: five-rows-and-third-width/HIGHER.md §1, first-gap-and-widthfree-third/THIRD.md §3, half-billion-and-middle-strips/FOLDED_CROSSES.md §3, nine-ten-and-core-fans/FLANK10.md §1, small-axis-and-width-free-reductions/FIRST_1000.md §1, inclusive-boundary-and-narrower-box/EFFECTIVE_FIRST_10000.md §§3,5, twelve-sixtyfive-and-seam-atlas/SIXTYFIVE.md §1. CROSS_LIFTS is the companion lemma in the present packet.

## 1. Two independent upper bounds on the loss

Suppose full-domain joint-record dominance in dimension $E$ on $k$ marks as in HIGHER. Then
$$
 \begin{split}
 g&\le(t-1)w,\qquad kBg+C_*\le pH+\min(\Delta_D,\Delta_P),\\
 \Delta_D&=k(k-1)\min\big\{g-\lceil g/(t-1)\rceil,\ (E-2(L-1))_+\big\},\\
 \ell&=\min\{k,1+\lfloor w/2\rfloor\},\qquad
 \Delta_P=p\big[k(k-1)-\ell(\ell-1)\big].
 \end{split}                                                    \tag{1}
$$
If $B\le b-k$, replace $\Delta_P$ by zero. The bound on $g$ is independent of record dominance.

**Dual count.** In $V/S$ let $W_i$ be the image of $T_i$ and let $\rho_s$ be the dimension of the sum of $s$ of the $W_i$. These ranks depend generically only on $s$: for generic pair and third marks and a general vector in the actual constant-rank kernel bundle the intrinsic spaces vary on an irreducible simultaneous open and are equivariant under permutations. For each of the finitely many subsets the generic rank is attained on an open, and these opens intersect. Submodularity makes the increments $\rho_s-\rho_{s-1}$ nonincreasing. We have $\rho_1=w$, $\rho_t=p$: before dividing by the outside radial marks, the quotient by the selected $t$ full pair tangents is the tensor product of the two quotients by the selected factor spans, of dimension $(a-t)(b-t)$. The other $r-t$ independently general products span it because $r-t\ge(a-t)(b-t)$ by the definition of $t$. This holds simultaneously for each selected subset and survives passage to $V/S$. Thus
$$
 \lceil g/(t-1)\rceil\le \rho_2-\rho_1\le w .
$$
Consequently the intersection of $C_i=Z\cap K_i$ with $C_j$ for distinct labels has dimension $p-\rho_2\le g-\lceil g/(t-1)\rceil$. It also has the older bound $(E-2(L-1))_+$ by THIRD §3.

Count as in FOLDED_CROSSES §3 using one map from the joint domain $\mathcal D$. Choose $Z$ and $k$ planes $C_i\subset Z$ of dimension $g$, with these upper bounds on intersections, using at most $pH+kgw$ parameters. Every private cell imposes $g$ independent linear conditions; a shared cell imposes $2g-\dim(C_i\cap C_j)$. Different cells are independent coordinates of the one map, with exactly $k(k-1)$ shared cells and none shared by three marks. The total cost is at least $kLg-\Delta_D$. Thus the generic record fibre has dimension at most $pH-kBg+\Delta_D$, or is empty. The intersection bounds are open, preserved by the allowed reparametrizations and valid at the genuine generic point; only these bounds, not the entire unrecorded flag, need be imposed on the fibre. Dominance transfers the upper bound, and HIGHER §1 gives the lower bound $C_*$ even at full support.

**Primal count.** Write $B_i$ for the genuine $B$-plane in the $i$th marked projective pair tangent domain mapping into $S$. Before quotient by the outside radials, the first $\ell$ such planes form a direct sum in $\mathcal D$ by CROSS_LIFTS since $w\ge2(\ell-1)$. For $\ell=1$ this is trivial; for $\ell=2$ the same two-arm proof applies with one other label. When the $(s+1)$st plane is added, its intersection with the preceding sum has dimension at most $2s$, because the entire new domain meets the preceding domains' sum only along two crossings per earlier mark. Thus
$$
 \dim\textstyle\sum_{i=1}^k B_i\ \ge kB-\sum_{s=\ell}^{k-1}2s
      = kB-k(k-1)+\ell(\ell-1).
$$
If $B\le b-k$, FOLDED_CROSSES §3 gives directness for all $k$. This lower bound on sum dimension is an invariant open condition in the joint domain. Choosing $S$ and the $k$ planes costs at most $pH+kBw$ and mapping their sum into $S$ costs at least $pkB-\Delta_P$ conditions. The same argument as for the dual count gives the second upper bound. The loss is multiplied by $p$, **not** by $g$. The counts are alternatives, not additive discounts on the same incidence.

## 2. A selected-count exit without records

At the original dimensions set
$$
 e=\lfloor Hw/g\rfloor+1,\qquad d=\lceil(H+e)/B\rceil.
$$
The proposed defect is impossible if
$$
 d\le a,\qquad \lceil(H+e)/d\rceil\le b-d,\qquad
 1\le e<a,\qquad e(a+b-e)\le r-d.                              \tag{2}
$$
Indeed $H+e\le d(m+j)$ and $eg>Hw$. FIRST_1000 §1, selected-count variation of (4), gives a nonzero annihilator of the old differential with full-spark coefficients in dimension $e$ on the $r-d$ old pairs. This uses its genuine contact selection, not the numerical large-axis theorem: select the $H+e$ directions evenly on $d$ marks in the actual preimages, retain a basis of their projected span and $e$ extras, and apply the moving-radial correction. The projected span may have dimension less than $H$. The selected lifts are independent modulo the selected radials by the second bound in (2) and the selected-count argument there. Since $e(a+b-e)\le r-d<ab$ and $e<a$, SIXTYFIVE §1 proves that the same differential is surjective at **every** such full-spark list on generic old pairs, a contradiction. Neither numerical first-axis cutoff is used. One can also substitute any $d\le a$ satisfying $H+e\le dB$ and the other gates.

## 3. Projection variant

Suppose instead there is a joint record in dimension $E_0=E-u$ with $0\le u\le g$. Add $u$ fresh product marks, independently general, keeping the contact data at the original dimensions. Set $p_0=p-u$, $g_0=g-u$. Then
$$
 k B g_0+C_*\le p_0 H+
 \min\left\{
 \begin{array}{l}
 k(k-1)\min\{(g-\lceil g/(t-1)\rceil-u)_+,\ (E_0-2(L-1))_+\},\\
 p_0[k(k-1)-\ell(\ell-1)]
 \end{array}\right\}.                                         \tag{3}
$$
As before the second loss vanishes if $B\le b-k$; the original charge and original $t$ are retained.

For clarity, FLANK10 §1 applies to recovery before its use of $B\le b-k$. Since $H+w\le E_0$, projection $\pi$ is injective on every original $S+T_i$: at each step a fresh product avoids each of finitely many proper spans because products span the quotient. Therefore the contact preimages in the marked domains are unchanged. Also $\pi(S)$ recovers $S$ by pulling back $\pi(S)\cap\pi(T_i)$ inside every original $T_i$ and summing, since $S=\sum_i J_i=\sum_i(S\cap T_i)$. This gives the same lower bound $C_*$ for the dimension of the projected family at fixed generic original and fresh marks. All these statements hold on a dense open by the simultaneous generic choice followed by fixing the pair marks. The primal proof of (1) now applies with $p_0,g_0$. For the dual proof the pair intersection is the old $C_i\cap C_j$ restricted to forms annihilating the $u$ fresh products. Each fresh product cuts its dimension by one until zero: any surviving nonzero form cannot vanish identically on products. This holds simultaneously on the same generic open, and gives the first bound in (3). No contact hypothesis is asserted at $E_0$.

**Scope.** These are necessary inequalities and an exit for genuine defects. They require actual joint dominance wherever a record is used. Passing a test by exhausting its finite set of integer witnesses is not a theorem on dimensions outside that checked set.
