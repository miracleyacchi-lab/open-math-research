# Five owners, low wide strip: live gate and coherent reserve

Scope: (a=5, bge2600, L=b+3, 5le t=c-Lle b/5) in the strict official domain. Small (t), the ceiling shortcut, and (5mid R) may be removed by the earlier first-gap/four-owner/divisible branches. The fixed geometrical inputs are LOW_DIAGONAL at `1936ed53cae4b34c0c7621bc9674300a962f2525`, MIXED_FIRST_INTERIOR §§1–4 at `460ee1606f18e241b197b20950df43c90e6314b1` and the normalized cubic-root cluster theorem there cited. This note separates the analytic low-width bound from the other large-width strips; there is no finite sampling.

## Exact budget and useful low-width improvements

Write (R=5m+h), (0<h<5), (D=2m-b), (r=t/b). For (tle25), the four-owner sufficient test is valid: (bge3t+8) and
[
 (5t-1)(6+t)le124cdot31<5200le2b.
]
For (tge26), failure of the ceiling shortcut gives (y=t-2Dgelceil(4h+1)/5ceil). The adjacent binary balances (u_i+u_{i+1}in{lfloor2h/5floor,lceil2h/5ceil}) then give (ell_g-n_ige1) for all (g,i), since for (h=1,2,3,4) the four lower bounds are (1,2,1,2).

From (R=lceil5bc/(L+c)ceil) follows
(bt/(2L+t)-2<D<bt/(2L+t)+2/5).
The increasing ratio (bt/(2b+6+t)) has its minimum at (b=2600,t=26) on the (tge26) strip, so (Dge11). If (tle b/5) then (D<b/11+2/5), (mge1300), and
[
 D/m=2D/(b+D)<.168,qquad K_g=m-D-u_gge.831m.
]
Expanding the critical-rounding error in (ell_g=t-D+3-u_g-u_{g-1}) gives (ell_gle rm+7): for example ((1+r/2)bt/(2b+6+t)=t/2-3t/(2b+6+t)), and the rounding error costs less than (2+r). Hence (ell_gle.207m).

Put (sigma=RL-cEge0), and use the fixed cyclic allocations of MIXED_FIRST_INTERIOR §1. Each interval of owner offsets (M_i-mu), (mu=R/5), telescopes to a difference of two fractional parts and has size at most (4/5). Its two neighboring shifts have the same bound. With (delta=2mu-b,	au=c-2mu,kappa=b-mu), one has (delta,	au,mu,kappage0) and (delta+	au+2mu+2kappa=2b+t+3le4.4m+3); the bilinear and slack remainders on any cyclic interval cost at most (25) by the separate terms of §1. Thus the cyclic potentials (C_i) have range (<3.70m). A common integer translation to the center, followed by one shift from (0,ldots,5), can avoid all five forbidden zero remainders, because each (d_i=D+u_i+u_{i+1}ge11) forbids at most one choice. Consequently the two regular group lengths (p) at every owner satisfy (|p-m/2|le2.11m/D+1) and (.30mle ple .70m). The other label genuinely splits into remainders in ([1,d_i-1]) with sum (d_i); the shifted potentials still satisfy every exact receiver demand.

## One genuine parameter family, not one independent reserve per receiver

Fix a receiver, let (ell,K) denote its two remaining dimensions and put (k=lceil N/ellceil) for its ordinary count parameter (N). For (Dle20) one may use (ellge14), (kle .268m), (d_ile22); for (Dge21), (ellge23), (kle .175m), (pge .398m), (d_ile .170m). Indeed (Nle3(m+1)), and these weaker bounds hold for this five-owner range. Both sets of bounds imply (pge d_i+k), (ple K), (3(D+2)le m), (2(D+2)+kle K). These are all the middle-space bounds required for the one-group reserve witness.

Use the actual full-neighbor, mixed-label and clustered rows of MIXED_FIRST_INTERIOR: differences of an ordinary middle arm and a third arm at the two respective labels give the differentiated first-direction term; the (W=U_icap U_{i+1}) coefficient plane cancels the full-neighbor component before taking the split limit. Its two mixed images lie on the prescribed opposite pair intersections. The triangle-plus-leaf dominance in §3 gives the genuine projected records for the two active donors in one quotient. This use of dominance is receiver-local, over a single irreducible family of ordered label lists, embeddings, first velocities and third factors.

Let (H) denote the regular plus assigned mixed span. In the proof of full rank, the normalized cubic-root theorem makes the projection of the *regular* span away from a general (k)-plane full. For an ordinary-only group, lifting this (k)-plane into the physical owner while avoiding the two marked images is possible: the projected sum of those images has dimension at most (2d_i), and (Kge2d_i+k). Put the lifts into the chosen one of the two groups, whose size is at least (d_i+k). The same result for an unassigned regular group of an active donor is the one-donor dominance/exact supplement passage of §3. These are separate witnesses for the nonempty rank opens (H+(operatorname{span}mathrm{group})otimesmathbf C^ell=Votimesmathbf C^ell), not prescriptions that every group contain one fixed (k)-plane. All opens hold simultaneously in the same irreducible parameter space. Once the group spans are fixed, its ordered basis may vary and leave its marked physical map unchanged (reparameterize the associated coefficient embedding). Hence ordinary simple tensors from the group supply successive nonzero quotient directions until full. This can be seen by first choosing the required pure tensors without a basis constraint (they span the whole projected group tensor space), then imposing the independence/open basis condition on that product parameter space. For an unused mixed singleton its ordinary vector and third factor are freely variable. Reversing the iterated limits witnesses an actual full rank minor; there is no assertion that projection commutes with arbitrary limiting specializations.

## Local rank and the two correlated mixed slots

Denote by (T=sum_{i=1}^2p_i n_i) the regular counts. Counting actual receiver allocations gives (T+sum_i(r_i+1)=Kell+sigma_g-N+p_1+p_2+2le Kell): here (sigma_gle .88m+3), (Nge3m), (p_ile.70m). The same identity gives (Tge(K-k)ell), since (p_ige r_i) and (Nle kell). For middle sizes (K) and (K-k) the normalized cluster tests plus pooling thus give rank (T) and ((K-k)ell), respectively. Their local hypothesis (p_i-lceil p_i n_i/ellceilge3) follows either from the gap (ell-n_ige5, p_igeell), or from (p_ige3ell) if the gap is at most 4. For the latter implication, (ell-n_i=2+y-(u_g+u_{g-1})-(u_i+u_{i+1})le4) gives (yle6); the lower bound (y>t^2/(2L+t)-4/5) then implies (r<.077) (insert the smallest (b=2600) and use monotonicity). The bound (ellle rm+7) suffices.

For deleting a set of (j=1,2) mixed slots, projection lowers (ell) to (ell'=ell-j). If both gaps were at least 3, the same normalized pooled bound holds by the preceding argument. Otherwise (yle4) implies (r<.065, D/m<.066, Kge.933m, ellle.072m). Allocate to cluster (i) up to (s_i=min(p_i-3,lfloor p_i n_i/ell'floor)) private columns, with total cap (K). Then (s_ige n_i), and the normalized test gives a full block on these private columns, or on any smaller width by projection. The corresponding gain after adding the selected entire third slots to the regular span is at least
[
 minigl(Kell-T, jK-sum_i[p_imax(n_i-ell',0)+3ell']igr).
]
For (j=1) the loss in the sum is at most (6ell) and gain exceeds either demand. For (j=2) the loss is at most (p_1+p_2+6ell); if (Dge20), (p_ile.607m) and the gain before the cap is at least (.220m>2(D+2)). If (D<20), the small-gap condition gives (ellle D+5le24) and (2K-1.40m-144>2(D+2)). The cap (Kell-T) is at least the total mixed demand by counting above. These three subset tests justify independent representatives for the actual mixed-slot planes in the quotient by the regular span. The previously established incidence supplies their genuine ordered data. After the simultaneous ordinary completion, openness at the finitely many receivers and interpolation of the actual integer-coefficient tangent minor give the exact official marks, fixed before the target tensor.
