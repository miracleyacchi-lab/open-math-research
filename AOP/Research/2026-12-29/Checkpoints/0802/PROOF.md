# Nonperfect positive offset Δ: multiple-star clustered relay at the shifted upper rank

Mathematical supplement to c0plus1-star-relay PROOF.md (the actual Hamming-family c0+1 result) and CP0785 perfect second-order proof. No Lean claim. The following gives true upper ranks under exact arithmetic gates for arbitrary integer offsets Δ≥1, including growing offsets, without claiming the generic lower rank for Δ>1.

## Statement

Let actual preceding factors \(d_1,\ldots,d_s\ge2\), choose a designated \(d_0=d_{j_0}\ge a-1\) with a≥3, and define
\[
 M=\prod_j d_j,\quad \nu=\sum_j(d_j-1),\quad p=a-1,\quad K=p(\nu+a-2),\quad
 c_0=p b+K,\quad c=c_0+\Delta,\quad r_0=M p b,\quad J=(M/d_0)\lceil d_0/a\rceil .
\]
Suppose b is divisible by \(\Delta+1\) and \(b\ge2(\Delta+1)\). Then at rank \(r_0+\Delta J\) the actual Segre format \((d_1,\ldots,d_s,a,b,c)\) has full ambient tangent span. Here \(\Delta\ge1\) is any integer. With affine tangent dimension \(S=a(b+\nu+a-2)+\Delta\) and ambient \(N=Mabc\), \(N-r_0S=M b\Delta\). Thus the displayed upper is the true upper critical rank exactly when
\[
 (\Delta J-1)S<M b\Delta\le\Delta J S .
\]
The latter inequality always holds; the first is an explicit arithmetic gate, not automatic. If d0 is divisible by a, J=M/a and the gate is \(a b>(\Delta J-1)[a(\nu+a-2)+\Delta]\), so for fixed other dimensions and offsets it holds for sufficiently large b, and also permits certain jointly growing offsets. Independence at r0 follows by embedding the perfect old c0 into c and using independent generic old core projections on each new C axis. No assertion of the remaining true lower rank is made here unless it is r0 itself.

## Actual old ordinary data and residual Δ-dimensional receiver quotients

Retain the original CP0785 ordinary marks in actual Hamming cells, but let the shared physical H have dimension K+Δ. The old H lists (same row exterior differences, predecessor row incoming differences) have K vectors in this larger H, independent by the same generic polynomial argument. The old core/exterior images plus the old actual corrected second-order relation columns span precisely these old directions in each receiver row quotient, leaving
\[
 \mathcal Q^{\Delta}_{e,\ell}= H/U_{e,\ell},\quad \dim\mathcal Q^\Delta_{e,\ell}=\Delta .
\]
This is the old central-plus-second-order span, not the central tangent alone. The genuine second-order correction remains the same formula because it uses actual designated-factor D motions, rowwise common B motion, and actual exterior radials; the H dimension increase does not change that argument. The following additional vectors will fill every \(\mathcal Q^\Delta\).

Use the same cell-fiber partition into consecutive blocks of size a, possibly one shorter. At the first cell u in each block, put **Δ actual stars** with common A-vector \(a_*^u\) outside its row hyperplanes, separate physical B marks and separate H marks \(h_{*,t}^u\), \(1\le t\le\Delta\). They are stationary in all D factors. For each such source cell use the same ordinary A pattern
\(u_{i,r}^u=a_r^u+t_i^u a_*^u\)
with a complement basis and distinct row slopes. In that source define its stars' B marks by
\[
 v_t^u(\tau)=\sum_{\ell}v_{\ell,t}^u B_\ell^u(\tau)
\]
where the coefficient columns will be assigned below. C marks \(h_{*,t}^u\) are freely chosen in the SAME enlarged H.

Choose these H star marks so that in every row of their OWN source cell, their images are a basis of \(\mathcal Q^\Delta_{u,\ell}\): each such basis determinant together with the old K independent directions is a nonzero polynomial on the independent star H choices, so all hold simultaneously. Each star's actual core gives \(W\otimes h_{*,t}^u\) modulo old core because its A vector avoids every old row hyperplane. Thus **all** Δ leftover row directions in its own source cell are killed by its stars' central core images. Exterior star radial columns into Hamming neighbors may further reduce their leftovers, but we need not count or prove independent these extra rows for an upper rank bound.

Use exactly the same D rate assignment as the c0+1 proof: for each source cell assign one ordinary mark index r to each of its a−2 old outgoing cells, all its rows moving only into that assigned receiver with distinct nonzero rates λ_i, and leave one r0 initially stationary. For full size-a blocks assign r0 a small \(\eta\lambda_i\) rate towards the final missing old receiver. For short blocks all assigned receivers are already covered by old outgoing edges; other outgoing directions can be ignored for the new star transfer. Old ordinary second-order matrices are invertible at η=0 by the same triangular partner argument; nonstar rates generic. All motions are along the ONE designated actual D factor. A normal exclusions and second-order \(\kappa\) conditions are the same nonzero polynomial opens as in c0+1. Multiple stars sharing a chosen a_* imposes no new obstruction to them.

## Actual ordinary-star kernel rows for each of the Δ stars

For source mark (i,r), star t, the W-combination
\[
 q_{*,t}^u(\tau)+\sum_{\ell\ne i}
           \frac{v_{\ell,t}^u}{t_i^u-t_\ell^u}q_{\ell,r}^u(\tau)
\]
is in the actual A/B tangent at q_{i,r}^u(τ), because in every B-frame row ℓ≠i its A-vector is proportional to \(u_{i,r}^u\). At its own row all A directions are available. Use its actual tangent at (i,r) with C factor w_{i,r}^u and subtract the star and other indicated ordinary C-replacements with that same physical direction. This is a central kernel relation, with first derivative into the assigned receiver e for r (and into the missing receiver for the r0 rate η). The derivative uses exclusively the designated D replacement and only old points of mark index r. Its scalar in target row ℓ≠i, times the H' class after old second-order span, is
\[
 v_{\ell,t}^u\left(
 \lambda_i\,\pi_\ell^e(a_*^u)+
       \frac{\lambda_i-\lambda_\ell}{t_i^u-t_\ell^u}
                              \pi_\ell^e(u^u_{\ell,r})
 \right)\,[h^u_{i,r}-h^e_{i,r}]
 \quad\text{in }\mathcal Q^\Delta_{e,\ell}. \tag{CΔ}
\]
The extra edge additionally has factor η; row ℓ=i contributes zero in the old quotient because this H difference is already an actual same-row exterior. This is the literal ordinary-star relation formula from c0+1 with a different star B vector, not a synthetic row.

## Clustered transfer of all Δ row directions

Put \(n=\Delta+1\), \(b=nB\) with B≥2. Partition B rows into B clusters of size n by their index modulo B, with the old permutation σ the cyclic shift by one. Then no two members of one cluster are adjacent along σ in either direction (including the cyclic wrap). Choose distinct local positions \(a_i\) within each cluster, distinct cluster centers \(z_H\), and source ordinary A slopes \(t_i^u=z_H+\zeta a_i\), with ζ small nonzero independent of τ and η. Throughout, the p source A marks in row i share this t_i, so every star relation still only uses the one ordinary mark index. Choose λ_i nonzero and distinct within each cluster. For star t take B coefficients \(v_{\ell,t}\) to be the columns of a fixed \((\Delta+1)\times\Delta\) Vandermonde matrix on the Δ+1 positions of each cluster, using distinct positive local nodes; deleting any one row gives an invertible square matrix.

Impose the following H conditions simultaneously with the K old basis conditions. For each assigned nonstar receiver e and target row ℓ, let its assigned source be u and its assigned mark index r. Require that the Δ vectors
\[
 \bigl[ h^u_{i,r}-h^e_{i,r}\bigr],\qquad
               i\ne\ell,\quad i\text{ in the same cluster as }\ell,
 \tag{HΔ}
\]
form a basis of \(\mathcal Q^\Delta_{e,\ell}\). This is a nonzero polynomial determinant condition on the SAME physical H variables: append these Δ differences to the old K defining vectors of \(U_{e,\ell}\). The latter involve only rows ℓ and σ^{-1}(ℓ). The appended source rows i are all distinct and differ from both of those rows by the nonadjacent cluster construction, hence their h variables are free independently of the K old list, and can be chosen to complete it to a basis. As usual each such determinant is individually nonidentically zero; their finite product meets all old H and star H rank opens. There is no requirement that all these bases of H use disjoint physical vectors across separate receiving quotients.

Choose each relevant assigned receiver A normal so \(\pi_\ell^e(u^u_{\ell,r}|_{\zeta=0})\ne0\) (and avoid the old excluded normals on actual slopes). These are nonempty opens; receiver is nonstar within its assigned block. The source t_i become distinct at ζ≠0; all old A-motion \(\kappa\) conditions and old local matrices can be held at actual ζ by the same source-pattern/genericity argument as c0+1.

Multiply each derivative column (CΔ) by ζ and pass to its finite coefficient limit. Off-cluster coefficients vanish. For fixed input row i, mark r, the surviving Δ directions—in target rows ℓ≠i in its cluster—are nonzero scalars times \([h^u_{i,r}-h^e_{i,r}]\), with scalar factor \(v_{\ell,t}(\lambda_i-\lambda_\ell)\pi_\ell^e(u_{\ell,r}|_{\zeta=0})/(a_i-a_\ell)\). As t ranges over the Δ stars, the deleted-row Vandermonde matrix \((v_{\ell,t})_{\ell\ne i,t}\) is invertible, and the other row factors are all nonzero. Hence these Δ columns span the separate target-row directions for this input i. For each target ℓ the Δ other cluster inputs i supply exactly the basis (HΔ) of its leftover quotient. Thus all bΔ residual directions for this assigned receiver are filled. This is full rank even before quotienting by any extra neighboring star radials.

The rank minor persists for actual nonzero ζ. At η=0 the old corrected second-order columns span their old incoming lists, and new ordinary-star first-derivative columns for all assigned receivers except the full-block missing ones are as just proved. The unassigned r0 column families have zero derivative at η=0 precisely and their derivatives divided by η have limit equal to the missing receiver's full clustered-transfer matrix. Select a basis in the old central span including all added star central columns, use sufficient old corrected second-order columns, and the ordinary-star first derivative columns (missing families scaled by η). At η=0 their limit images span every leftover receiver quotient: each source cell is killed by its Δ stars' central cores, each nonstar cell is assigned and has its Δ-per-row directions filled. Thus the corresponding combined rank minor persists at actual nonzero η; no claim that the old second-order span itself stays fixed under η is needed.

Finally at fixed nonzero ζ,η choose actual ordinary+star points with parameter τ. Old corrected combinations divided by τ² and new genuine ordinary-star derivative relations divided by τ are tangent columns with finite coefficient limits; together with central pivots they have full ambient rank in the limit, hence for generic τ. This proves the upper statement.

## Limitations

The cluster-size divisibility condition (b multiple of Δ+1) is genuine in this version, and the exact arithmetic must be met to say true upper. General uneven clusters and the lower true rank r0+ΔJ−1 are not claimed here. For arbitrary Δ the construction is not based on fitting finite data: it uses the actual Hamming second-order global relay and the independent deleted-row star Vandermonde transfers on the newly enlarged Δ-dimensional row quotients. No Lean verification.
