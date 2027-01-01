# Removing the B-width divisibility gate in arbitrary-Δ nonperfect upper relay

This is a separate mathematical supplement to the audited arbitrary-Δ multistar upper proof (aop-arbitrary-order-c0plusdelta-multistar-20270101/PROOF.md). It does not alter that proof, its manifest or its arithmetic. No Lean claim or priority assertion. The construction uses the SAME r0+ΔJ points, no added point because of an uneven terminal cluster.

## Strengthened width gate and exact unchanged critical rank

Use exactly the prior physical Hamming-cell parameters:
\[
 M=\prod_j d_j,\ \nu=\sum_j(d_j-1),\ p=a-1,\ K=p(\nu+a-2),\
 c=p b+K+\Delta,\ r_0=M p b,\ J=(M/d_0)\lceil d_0/a\rceil
\]
with \(a\ge3,\Delta\ge1,d_0\ge a-1\), where d0 is the designated actual D-factor. The upper rank \(r=r_0+\Delta J\) is full now for **all integer b≥2Δ(Δ+1)+1**, without any divisibility requirement. The earlier divisible-b gate remains valid and may give a smaller b. Larger c/gap arithmetic is unchanged:
\(N-r_0S=M b\Delta\), \(S=a(b+\nu+a-2)+\Delta\).
The theorem gives a TRUE upper critical proof only if
\[
 (\Delta J-1)S<M b\Delta\le\Delta J S
\]
(the latter always holds). In particular if d0 is divisible by a, J=M/a and the first equivalent gate \(a b>(\Delta J-1)[a(\nu+a-2)+\Delta]\) remains. The singleton below is an existing ordinary B-row, **not a new star or any added rank or column**. Lower true-rank scope is unchanged.

## 1. Two useful cluster sizes tile every large b (at most one singleton)

The old proof used size \(n=\Delta+1\) ordinary clusters (one star-index deleted-row Vandermonde matrix per cluster). We retain them, and introduce fully transferable clusters of size \(m=2\Delta\) below. Put g=gcd(n,m)=gcd(Δ+1,2)∈{1,2}. If g=1, choose \(0\le j<n\) so \(jm\equiv b\pmod n\); the stated threshold makes \(b-jm\) nonnegative and a multiple of n. If g=2, take \(\epsilon=b\bmod2\) and represent \((b-\epsilon)/2\) as a nonnegative integer combination of the coprime n/2 and m/2 by the same modular-choice construction (the given bound exceeds their product). This represents b by clusters of sizes n,m and possibly one ordinary singleton (ε=1); for Δ=1 both non-singleton sizes coincide and the same representation gives pairs and possible singleton.

Arrange these clusters as contiguous intervals of the cyclic B indices, each of length at most L_max=2Δ (including the singleton), and now choose the old B-relay permutation \(\sigma(i)=i+2\Delta\bmod b\) rather than necessarily step one. This is a derangement because b≥4Δ+1. No two members of any cluster are neighbors under this σ in either direction: their ordinary index difference within the contiguous cluster has magnitude ≤2Δ−1, whereas σ or its inverse has cyclic-distance ≥2Δ. Thus every target row ℓ has predecessor \(i_0=\sigma^{-1}(\ell)\) in a DIFFERENT cluster; all such predecessors are distinct. The old second-order relay proof works for ANY derangement σ, with no use of step one. In particular its exact K old H directions per receiver-row are still the same exterior at row ℓ and incoming at its predecessor. The row cluster ordering introduces no change to the cell graph, star count, ordinary count, or tangent dimension.

## 2. New 2Δ cluster: actual H-difference data and Fourier full-rank witness

The physical point parameters, source hyperplane pattern \(u_{i,r}=a_r+t_i a_*\), common B-frame movements, old second-order relation corrections, source star mark count Δ, and assigned ordinary-star actual relations are EXACTLY those in the previous multistar upper proof. On the special cluster of n'=2Δ rows, use local parameters \(a_i\) all distinct n'-th roots of unity, and let \(t_i=z_H+\zeta a_i\) with center different from all other clusters. For each assigned ordinary mark r in its source cell u use the local source D-rate scalar \(\lambda_i=a_i^\Delta\) in its assigned direction e (with the same extra-edge η factor for the unassigned r0 star-receiver case). All rates nonzero; coincident λ_i values are allowed here since the Fourier row-rank proof below handles those zeros in differences. The one-mark-assigned old local transfer matrices at η=0 only require these rates nonzero, not pairwise distinct. For the Δ star B vectors on this cluster use coefficients \(v_{j,t}=a_j^t\), \(t=0,\ldots,\Delta-1\).

Fix one assigned receiver e, one source mark index r, and this special cluster. We will witness a nonzero local transfer determinant by an explicit specialization of their SAME physical H mark differences, not by independently postulating quotient maps. The enlarged H has dimension K+Δ. Decompose this common vector space for the rank witness as \(H=H_1\oplus H_2\), with \(\dim H_1=\Delta+1,\ \dim H_2=K-1\). Use basis coordinates on H_1 and set
\[
 w_i=(1,a_i,a_i^2,\dots,a_i^\Delta)\ \in H_1 .
\]
For each row i in the special cluster choose the physical exterior difference \(h^u_{i,r}-h^e_{i,r}=w_i\). In the K old directions defining \(U_{e,j}\) at any target row j in the cluster, this specific difference belongs to the exterior list at row j. Choose the remaining K−1 old physical differences in that list to be a basis of H_2. Then
\[
 U_{e,j}=\langle w_j\rangle\oplus H_2,\qquad H/U_{e,j}\simeq H_1/\langle w_j\rangle .
\]
These H assignments can coexist for all target rows j in the chosen special cluster: each old K-list uses precisely its own row j and its predecessor σ^{-1}(j), the latter outside the cluster; those predecessor rows are all distinct. Thus no two lists for this cluster require assigning the same row variables (they meet neither on cluster rows nor on predecessor rows). Within each list the receiver row baseline can be set to zero, and source marks freely assigned to the indicated independent H directions. There is no repeated assignment of any source difference used as a w_i. On the resulting Δ-dimensional row quotient take the explicit coordinates
\[
 L_{j,h}(x)=x_h-a_j^h x_0,\quad h=1,\ldots,\Delta
\]
on H_1, vanishing on H_2; applied to w_i they give \(a_i^h-a_j^h\). This is an isomorphism of the actual quotient and is used only at this polynomial rank witness.

The old ordinary-star true derivative formula (CΔ) of the prior proof remains valid on the actual physical points. After multiplying by the cluster parameter ζ and taking its finite coefficient limit, contributions from distinct clusters vanish and the target row j/source row i≠j entry (after a nonzero row scalar) in this specialization is
\[
 a_j^t\frac{\lambda_i-\lambda_j}{a_i-a_j}
        (a_i^h-a_j^h) \quad (h=1,\dots,\Delta),
 \qquad t=0,\ldots,\Delta-1.
 \tag{F0}
\]
The diagonal is zero: at the actual row i the source ordinary exterior direction is in \(U_{e,i}\); algebraically λ_i−λ_j is zero at i=j. Other nonzero factors in the formula, \(\pi_j^e(u^u_{j,r}|_{\zeta=0})\), can be chosen nonzero on the receiver A-normal open and divided out. We prove this square matrix of size \(2\Delta^2\) full rank.

Suppose a linear combination of its source columns vanishes, with coefficients \(r_{i,t}\) and \(R_i(x)=\sum_{t=0}^{\Delta-1}r_{i,t}x^t\). For every target j,h we have
\[
 \sum_{i\ne j}(\lambda_i-\lambda_j)R_i(a_j)
                 (a_i^h-a_j^h)/(a_i-a_j)=0.
\]
Use the elementary divided-difference expansion
\((a_i^h-a_j^h)/(a_i-a_j)=\sum_{\ell=0}^{h-1}a_i^{h-1-\ell}a_j^\ell\).
Successively h=1,…,Δ removes lower powers, giving
\(\sum_i(\lambda_i-\lambda_j) R_i(a_j)a_i^s=0\) for s=0,…,Δ−1; include i=j since its λ-factor vanishes. Set \(F_{s,t}=\sum_i a_i^s r_{i,t}\) with s modulo 2Δ. Since \(\lambda_j=a_j^\Delta\), these identities at every root of unity become
\[
 \sum_{t=0}^{\Delta-1}F_{s+\Delta,t}z^t
     -\sum_{t=0}^{\Delta-1}F_{s,t} z^{t+\Delta}=0\pmod{z^{2\Delta}-1}.
\]
The left polynomial has degree at most 2Δ−1 and vanishes at 2Δ distinct roots, so it is zero; the two exponent sets are disjoint. Thus \(F_{s,t}=F_{s+\Delta,t}=0\) for all s=0,…,Δ−1 and every t. These are all 2Δ Fourier frequencies; the Vandermonde transform in i is invertible, and all r_{i,t}=0. This proves the special-cluster full rank.

For each assigned receiver and each special cluster, this establishes a nonzero determinant/rank minor in the underlying actual H marks and local A/motion parameters, by the physical basis assignment above. Different receiver witnesses need not use the same H specialization: each polynomial is nonzero on the single irreducible ambient physical H-parameter space, so their finite intersection with the old H-list independence and ordinary cluster transfer conditions is nonempty. Local source a_i and star B coefficients can be fixed as described for the special cluster, and the receiver A norm nonvanishing is generic; no coefficient-index dependency is assumed independent if it represents the same actual mark. The source-star A patterns use actual small nonzero ζ so all row slopes are distinct, and the old generic A-conditions remain nonempty opens as in the prior proof. The roots of unity are just characteristic-zero witnesses for nonzero minors; polynomial openness suffices for rational physical points as well.

## 3. Ordinary clusters, singleton, and common lifting

In size Δ+1 clusters retain the earlier deleted-row Vandermonde transfer into all Δ-dimensional row quotients, with actual H lists independent of the predecessor row because σ maps out of every cluster. These transfers and the special size-2Δ transfers are disjoint at the rescaled coefficient limit ζ=0 (ordinary-star derivative entries between distinct centers vanish after multiplying by ζ). Thus they fill all leftover row quotients except the possible singleton.

At a singleton row j, choose every one of the Δ existing stars' B coefficient there nonzero, and independently choose their physical H marks so their Δ projections in \(\mathcal Q^\Delta_{e,j}\) form a basis for each assigned receiving cell e. The nonzero A-star normal factors are generic. These are nonempty polynomial opens on the SAME Δ H-star marks: for any one receiver-row basis requirement the old K H list is independent, and choosing Δ star marks to extend it to a basis is possible. The product with the other star-source H-basis opens and transfer minors remains nonzero. The actual existing star exterior D-radials then fill the singleton Δ-dimensional quotient after projecting away the ordinary and special cluster directions (which already fill all their own rows). No added points, added radial count, or change to r is made. When there is no singleton this extra condition is unnecessary.

All same-cell star cores still eliminate the own source leftovers by the old source H-star basis conditions. The old second-order corrected ordinary relations still give all K incoming/exterior directions except the Δ-dimensional row residues. The sparse old D-rate assignment in source star cells uses one ordinary mark index per outgoing old edge; after adding the missing-edge η direction, the unassigned ordinary-star derivative columns vanish at η=0 and have the displayed local transfer after dividing by η. Thus the joint η-limit with old second-order basis plus all new ordinary-star derivatives (multiplied by ζ as before) and the original star exterior radial columns spans the central quotient. The proof of the previous multistar theorem using actual nonzero ζ,η and finally τ gives full rank \(r_0+\Delta J\). Singleton exterior directions may be included among central pivots; they are actual star columns already present, not auxiliary point data.

This removes the width divisibility gate for arbitrary positive Δ at the stated exact large-b threshold, while preserving physical factor count and rank. It does not assert general true lower rank or non-root-specialization numerical verification of all cases. The mathematical rank proof uses finite Fourier algebra on each special cluster whose size depends only on Δ, plus generic nonzero polynomial intersections for unbounded b, and does not enumerate macro dimensions.
