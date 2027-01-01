# The first nonperfect step c0+1: extra star relay and clustered ordinary-star first derivatives

Status: mathematical proof proposed for independent audit; not Lean. Extends the actual Hamming-cell perfect second-order theorem CP0785 and its underlying four-factor proof. Uses old second-order vectors AND new actual ordinary-star FIRST derivative vectors. No priority claim. The lower rank is closed when only one added star is needed (in particular four-factor d=a−1 or d=a), and is explicitly NOT claimed in the other cases.

## Scope and rank arithmetic

Let actual dimensions \(d_1,\dots,d_s\ge2\), \(a\ge3\), \(b\ge4\), and choose a designated \(d_0=d_{j_0}\ge a-1\). Put
\[
 M=\prod_j d_j,\quad \nu=\sum_j(d_j-1),\quad p=a-1,\quad
 K=p(\nu+a-2),\quad c_0=p b+K,\quad c=c_0+1,\quad r_0=Mpb.
\]
The old perfect theorem holds at c0. At c the affine tangent dimension is \(S=a(b+\nu+a-2)+1\), the ambient vector dimension \(N=Mabc\) satisfies \(N-r_0 S=Mb\). Let
\[
 J=(M/d_0)\lceil d_0/a\rceil.
\]
We prove that rank \(r_0+J\) fills the ambient for all the stated parameters. It is the TRUE upper critical integer if \((J-1)S<Mb\le JS\); the second inequality always holds since \(J\ge M/a\). When \(d_0\) is divisible by a, \(J=M/a\) and the first inequality holds for all sufficiently large b, explicitly when \(a b>(J-1)(a(\nu+a-2)+1)\). Even without divisibility the exact inequality is the gate for claiming true upper.

**All ranks when J=1.** For one D factor of dimension d=a−1 or d=a, J=1 and the true ceiling is \(r_0+1\); the floor r0 is independent at c=c0+1, by embedding the perfect old format in the last-factor hyperplane and adding the r0 new-axis radial columns. These are independent for a generic old perfect tuple: its r0 projected simple tensors in the other factors can be independent (choose distinct coordinate points since r0<Mab), and the nonempty radial-rank open meets the old perfect-rank open. Their new-axis directions are disjoint from the old tangent image. Hence both true adjacent critical ranks are proved and all ranks in these nonperfect families follow. When J>1 this argument only gives independence at r0 (not necessarily the true floor \(r_0+J-1\)); upper-only scope is maintained.

## 1. Retain the old physical ordinary points but enlarge H by one dimension

Use all the CP0785 ordinary marks in the full actual Hamming cell system, with c now one greater. Each cell u has p ordinary marks per B-row i, with (own notation) \(u^u_{i,r}\in A\), \(w^u_{i,r}=f_{i,r}+h^u_{i,r}\), and actual B motion \(B_i^u(\tau)=e_i+\tau\beta_u e_{\sigma(i)}\) common across its p marks. The actual C space is \(C=U\oplus H'\), \(\dim H'=K+1\); all the old h marks are free in this SAME enlarged H', not artificially confined to a fixed K-dimensional subspace. This distinction permits new residual directions to vary by row.

Initially use the old directed graph: each cell sends to its next a−2 distinct cells in the designated-factor cyclic fiber. The old second-order coefficient formula (T) of the perfect theorem is valid here verbatim, though the H vectors (H) now form an independent K-tuple in H' rather than a full basis. Its source ordinary relations and actual D/C corrections did not use dim H=K; every same-row D-correction still vanishes by genuine exterior radials. Choose \(\sigma\) the cyclic permutation on B rows, and retain the old generic A conditions and independent H tuples.

At τ=0 the old core and exterior images give, for receiver e, row ℓ, a quotient \(H'/\langle h^c_{\ell,r}-h^e_{\ell,r}:c\sim e\rangle\). After including all old corrected SECOND-order relation images, the remaining quotient is
\[
 H'/\,U_{e,\ell},\qquad U_{e,\ell}=
 \left\langle
 h^c_{\ell,r}-h^e_{\ell,r}\ (c\sim e),\
 h^c_{i,r}-h^e_{i,r}\ (c\in{\rm In}(e),\ i=\sigma^{-1}(\ell))
 \right\rangle . \tag{Q1}
\]
Each list has K vectors, independent by the same polynomial argument as in the old theorem, so this quotient has dimension one. Denote a nonzero covector killing this K-space by \(L_{e,\ell}\) (computed via its maximal minors). Adding all old second-order images is legitimate for a full-rank lifting: use the actual corrected column combinations divided by τ², as in CP0785. We never claim that those images are central unperturbed columns. The old coefficient matrix transfers onto the entire incoming list when the old sparse D-rate assignments are chosen invertibly as below. All old-opposite quotient additions are in actual cell-row coordinates.

## 2. Partition cell fibers and add J physical stationary stars

In each fiber of the designated coordinate, partition its cyclically ordered d0 labels into consecutive blocks of size a, except possibly a final shorter block. Put one star in the first (source) cell u of every such block. This gives J stars; all their other D factors and their designated D factor are stationary. In source u choose an A-vector \(a_*^u\), a complement basis \(a_1^u,\ldots,a_p^u\) (together they form a basis of A), and choose that source's ordinary A marks as
\[
 u^u_{i,r}=a_r^u+t_i^u a_*^u,
\]
where the t_i^u are pairwise distinct actual scalars within this source cell. Thus the p ordinary marks on a row span a hyperplane avoiding \(a_*^u\); its normal may be normalized by \(\pi_i^u(a_*^u)=1,\ \pi_i^u(a_r^u)=-t_i^u\). Different rows have different hyperplanes and each ordinary A mark avoids every other row in the same cell.

Use the actual star B mark \(v^u(\tau)=\sum_{\ell}v_\ell^u B_\ell^u(\tau)\) with all constant \(v_\ell^u\ne0\), and C mark \(h_*^u\in H'\) freely chosen. Thus its W mark is \(q_*^u(\tau)=a_*^u\otimes v^u(\tau)\). This star uses only the actual single B factor; there is no virtual factor movement.

At τ=0 its own core fills \(W\otimes h_*^u\) modulo the old core, since \(T_{q_*}+P^u=W\): its A vector avoids every old row hyperplane. Choose \(h_*^u\) so \(L_{u,\ell}(h_*^u)\ne0\) in every row; this kills the remaining one-dimensional row quotients in its source cell after the old second-order span. Its actual D replacements into every Hamming neighbor e give additional one vector in those residual quotients, with row coordinates
\[
 v_\ell^u\,\pi_\ell^e(a_*^u)\,L_{e,\ell}(h_*^u). \tag{Rad}
\]
For each assigned nonstar cell e (within that source's block), we ensure all coordinates of (Rad) nonzero. Such e is a true neighbor along the designated factor. Choose the A and H stars generically so these conditions hold simultaneously. Thus after the old central and second-order spans, any nonstar receiver residual has b one-dimensional row coordinates, further quotiented by at least its own assigned star radial (and possibly other neighboring star radials). We will fill it using actual ordinary-star first derivatives from its assigned source. No independence of new exterior/star conditions or exact dimension after their addition is assumed here; upper proof only needs fullness.

## 3. D rates: old second-order rank survives, and ordinary-star relations are recipient-specific

The source u is the first cell of a block. Its old outgoing a−2 neighbors are its next a−2 cyclic cells. Assign one distinct ordinary mark index r to each of those old outgoing cells (a−2 of the p indices); write r0 for the one unassigned index. In that source, every row's r mark moves in its assigned receiver direction with a nonzero rate \(\lambda_i^{u,r}\). Its rates to all other cells are zero. The unassigned r0 is initially stationary. All star D marks themselves stationary. Other (nonstar) cells choose generic rates supported on their old graph.

The old second-order local partner transfer matrices are invertible at these particular source rate assignments, provided their A \(\kappa\)'s from the old proof are nonzero. For fixed source mark r0, every partner s is assigned a unique receiver e_s, and its rate difference has only that receiver direction, giving a diagonal matrix. For fixed r assigned e_r, the r0 partner column is supported only at e_r and nonzero, and each other s partner is supported at e_r and a distinct e_s with the e_s entry nonzero. Expanding along the r0 column/row leaves a diagonal matrix. Thus the old proof works for all ordinary marks in the star cells even with this specialization, and for other cells use the original generic determinant open. The old second-order relations therefore span precisely the incoming lists in (Q1) at the initial rate assignment.

Each full size-a block has exactly one nonstar cell not in its star's old outgoing list: its final cell. For that block we will give r0 an additional rate \(\eta\lambda_i^{u,r0}\) toward that cell, with η a new small parameter. In shorter blocks (≤a−1) all assigned recipients already lie in the old outgoing list, so r0 stays stationary. Some outgoing directions of a short block's star may belong to other blocks; assign them marks as well for the old map, but we can ignore their new-star relation families. For full blocks only, the extra direction is still a genuine single designated-factor neighbor. The old second-order explicit corrections remain actual and valid at all η; their images may change in the central quotient, continuously/rationally in η. We will use a joint rank limit with rescaled new columns, not assert that the old incoming span is unchanged.

## 4. Ordinary-star true kernel relations and a Cauchy transfer into the leftover 1D rows

Fix a star source cell u, ordinary point (i,r) there. For the chosen A-pattern and common B frame, the W-vector
\[
 V_{i,r}(\tau)=q_*^u(\tau)+
             \sum_{\ell\ne i}\frac{v_\ell^u}{t_i^u-t_\ell^u}
                             q_{\ell,r}^u(\tau)
\]
lies in the affine A×B tangent at q_{i,r}^u(τ): in any B-frame row ℓ≠i its vector equals \(v_\ell^u/(t_i^u-t_\ell^u)\) times \(u^u_{i,r}\), and in its own row full A variation is allowed. This uses actual independently moving B-frame, invertible for generic τ (at τ=0 it is the coordinate basis); the coefficients are fixed. Thus use the actual source ordinary A/B tangent in direction V_{i,r}(τ), with that point's D and C marks; subtract the source star C-replacement with direction \(w^u_{i,r}\) and the ordinary q_{\ell,r} C-replacements in that same direction with the displayed coefficients. At τ=0 this is an actual central relation. There is only one actual D-factor motion; first derivative into receiving cell e uses the rate differences multiplying the q-vectors. Crucially all ordinary source marks in this relation have the SAME r index. The star D rate is zero, and only assigned receiving cell e_r is involved for that mark (or, for full-block r0, only the new η edge).

For every row ℓ≠i in that receiver e, the derivative A-normal projection is
\[
 v_\ell^u\left(
 \lambda_i\,\pi_\ell^e(a_*^u)+
 \frac{\lambda_i-\lambda_\ell}{t_i^u-t_\ell^u}\,
                    \pi_\ell^e(u^u_{\ell,r})
 \right), \tag{Cauchy}
\]
times \(\eta\) for the extra r0 edge, and times the common C image \(h^u_{i,r}-h^e_{i,r}\) in receiver e's H' quotient. At ℓ=i the A coefficient may be nonzero, but its H image is killed by the OLD exterior basis in (Q1), since u\(\sim\)e at the actual same B row i. Hence the diagonal entry in the leftover one-dimensional row quotient is zero. Denote by \(A^e_{\ell i}\) the scalar after applying \(L_{e,\ell}\) to the H image in (Cauchy). The η factor is omitted when defining A^e for the extra edge (we will rescale its whole derivative column by η).

We now make the b source columns for a fixed assigned nonstar receiver e span ALL b leftover one-dimensional row coordinates after adjoining the assigned star radial. This is a one-side rank witness that can be made simultaneously for all assigned receivers.

Pair the B indices so each matched ordered pair i↔ℓ has \(i\ne\ell,\ \ell\ne\sigma(i)\) in both orientations. This is possible for b≥4: when b is even pair opposite cyclic indices (distance b/2≥2); when b is odd pair the first b−1 indices at distance \((b-1)/2\ge2\), leaving the last singleton. For each star source choose t_i^u in close pairs: \(t_i^u=z_{\rm pair}+\zeta a_i\) with distinct pair centers, distinct local a_i within a pair, and for the odd singleton its own distinct center. Here \(\zeta\ne0\) is small and independent of the tangent parameter τ and extra edge parameter η. Choose all \(\lambda_i\ne0\) with \(\lambda_i\ne\lambda_\ell\) on matched pairs (e.g. distinct across all i).

We require each paired input H vector to have nonzero leftover projection:
\[
 L_{e,\ell}(h^u_{i,r}-h^e_{i,r})\ne0\quad\text{for the matched }i,\ell .
\]
These are nonempty simultaneous H-polynomial opens: the K old defining vectors of \(U_{e,\ell}\) involve rows ℓ and σ^{-1}(ℓ), whereas paired i differs from both. Thus \(h^u_{i,r}-h^e_{i,r}\) involves entirely free H variables distinct from those K rows; it can complete that independent list to a basis. Each corresponding determinant nonidentically zero; use the product with all old H rank conditions and star radial nonzero conditions. This is the SAME physical H data, not a separate copy per receiver.

Also choose \(\pi_\ell^e(u_{\ell,r}^u)\ne0\) at the coefficient limit \(\zeta=0\) for the assigned nonstar receivers, and \(\pi_\ell^e(a_*^u)\ne0\). These are nonzero polynomial conditions on their unrestricted receiver A frames; the displayed source A vectors at the limit are nonzero. Now multiply the b derivative columns (Cauchy) by ζ and pass to coefficient limit ζ=0. Only matched off-diagonal entries survive, with coefficients
\[
 v_\ell^u\frac{\lambda_i-\lambda_\ell}{a_i-a_\ell}
       \pi_\ell^e(u_{\ell,r}^u|_{\zeta=0})
       L_{e,\ell}(h^u_{i,r}-h^e_{i,r})\ne0 .
\]
All other row/column pairs have different centers or the identically zero diagonal. Therefore the limit matrix on paired rows and columns is a nonzero weighted permutation, with no components outside those rows; if b even it already has rank b, and if b odd it spans the b−1 paired coordinates. In the odd case adjoining the assigned star radial (Rad), nonzero at the singleton, fills all b. The minor persists at actual small nonzero ζ. This proves the required per-receiver rank also after further quotienting by any additional star radials.

### Simultaneous A conditions and the order of these parameter limits

The source A-pattern at actual ζ≠0 is maintained throughout; it is needed for recipient-specific transfer. All old A conditions remain nonempty polynomial opens while restricting to these source patterns. In one source cell its marks are independent and row normals are pairwise distinct (different t_i), and ordinary marks avoid its other row hyperplanes. For an old edge between cells, the \(\kappa\) numerator from the perfect proof is nonidentically zero even if either cell is a star source: receiver row i and row σ(i) normals are independent (distinct normalized normals in a patterned source), and independent source A basis marks can be chosen so the paired vectors have nonzero relevant evaluations and that numerator is nonzero. For a fixed row t_i any independent p A marks can be realized by a suitable complement basis \(a_r=u_{i,r}-t_i a_*\). Neighbor outsider conditions are likewise nonidentically zero. Thus on the irreducible parameter space with independent source bases, pair t-centers/ζ choices, independent nonstar A frames and other variables, the product of these old A nonvanishing conditions and the new transfer nonzero minors can be chosen nonzero. The pair degeneration itself is only a witness of a transfer minor; actual old rank uses nonzero ζ with distinct row t_i. The H opens and old generic nonstar D determinants intersect as before.

For fixed such actual A/H/ζ parameters, at extra-edge η=0 select old corrected second-order coefficient columns spanning their image modulo the central old+star image (some may be redundant in the star cells, choose a basis). For the nonmissing assigned receivers, use the source ordinary-star first derivative columns just proved; their limits at η=0 span the leftover row quotients modulo their assigned radials. For each full block's missing receiver use its r0 first derivative columns divided by η; these are actual η multiples at the chosen A-pattern since their combinations involve only that stationary/unassigned mark index, and the added η direction is the only nonzero rate of those marks. Their η→0 limits are exactly the missing per-receiver Cauchy columns. At η=0 this collection of limit columns together with the central image and selected old second-order images spans the entire ambient modulo central image: the source cells' leftovers are killed by star core, all nonstar cells are assigned to one of the proved transfers. Consequently a full-size minor of the combined projected images is nonzero at η=0 after this harmless rescaling. The old second-order vectors may change as η varies; because the combined minor is nonzero at the limit, it remains nonzero for actual small nonzero η. This is not an assumption that the old H span stays fixed after adding the missing edges.

Finally fix such actual ζ and η. All the old corrected tangent combinations divided by τ², and the additional ordinary-star relations divided by τ (and by the now fixed nonzero η where appropriate), are genuine linear combinations of actual tangent columns over K(τ). Choose central pivot columns spanning the central old+star image. The limits of these columns and the corrected relation combinations span the entire ambient by the combined argument. Hence some full ambient minor is nonzero for generic τ, so rank \(r_0+J\) fills. As shown in the opening, this proves the true upper critical rank under its exact arithmetic inequality, and for J=1 gives the full nonperfect classification by the lower embedding argument.

## Remaining directions

This proof covers c0+1 with d=a−1 or a (full all-rank) and the actual Hamming upper theorem under its star-count gate. It does not yet prove the lower true critical rank for J>1 or handle arbitrary fixed offset Δ (which requires multiple leftover directions per row and several stars per block). It does not fuse factors, assume an all-ranks same-sign induction, or treat the c0 perfect result as automatically proving adjacent ranks. No Lean certification.
