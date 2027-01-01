# Removing B-width divisibility from square-minimum arbitrary positive offsets: lower rank

Mathematical supplement to the independently derived square-minimum all-rank arbitrary-Δ proof (aop-square-minimum-c0plusdelta-all-ranks-20270101/PROOF.md), the local Fourier divided-difference lemma, and the new unrestricted-Δ upper proof. It modifies only the lower width divisibility gate by adding genuine nonregular transfer clusters, while retaining enough untouched regular clusters for its fixed-size constant-direction proof. No Lean or priority claim.

## Theorem

Let \(d=a\ge3,\ \Delta\ge2,\ m=\Delta-1,\ p=a-1,\ K=p(2a-3)\). Let
\[
 R=2\max\{\lceil m(K+1)/\Delta\rceil,\ m(m+1)\},\qquad
 B_*=\Delta(R+4)+(\Delta-1)(2\Delta-1).
\]
For every integer b with no congruence restriction and
\[
 b\ge\max\{B_*,\ 2\Delta(\Delta+1)+1\},\qquad
 ab>(\Delta-1)[a(2a-3)+\Delta],
\]
the format \((a,a,b,c)\) with \(c=p(b+2a-3)+\Delta\) has expected dimensions at all secant ranks. Indeed \(r_0=apb,\ N-r_0 S=ab\Delta,\ S=a(b+2a-3)+\Delta\). The true adjacent ranks are \(r_0+\Delta-1,\ r_0+\Delta\), with the strict inequality in the gate. The unrestricted upper proof applies with J=1 and gives full at \(r_0+\Delta\). This supplement proves independence at \(r_0+m\) for the lower without requiring b divisible by Δ or Δ+1. The earlier divisible-width theorem and its smaller threshold remain valid.

## 1. Choose ordinary clusters and a derangement with reserved regular pairs

Let t be the unique integer \(0\le t<\Delta\) congruent to \(-b\pmod\Delta\). Use t special clusters of size \(2\Delta-1=2m+1\). The remaining row count \(b-t(2\Delta-1)\) is a nonnegative multiple of Δ and, under b≥B*, includes at least R+4 regular clusters of size Δ. Reserve R of those regular clusters and pair them into R/2 pairs. Define the old B permutation σ on each reserved cluster pair by swapping corresponding indices in the two equally sized clusters. On the remaining indices arrange clusters as consecutive blocks in a cyclic order and shift by \(2\Delta-1\) positions. The remaining at least four regular clusters give length ≥4Δ, hence this shift is a nontrivial derangement and no two members of a cluster are neighbors under it. On the whole B index set σ is a derangement and every predecessor row of a cluster member lies in a different cluster. The CP0785 old second-order proof and the square lower proof work for any such σ; no special step-one property is intrinsically needed.

The reserved cluster pairs have two useful features:
* for source C-column rank we can select all Δ rows of one cluster in each reserved pair; their row/predecessor pairs are mutually disjoint. There are ΔR/2≥m(K+1) such selected rows;
* for nonstar constant directions, select ONE row in one cluster per reserved pair. Its entire ordinary cluster and its predecessor in the paired cluster are disjoint from the corresponding sets of other selected rows. There are R/2≥m(m+1) such selected rows.
These will replace the old alternating cyclic cluster selection. The special clusters are NOT used in either constant-direction witness.

## 2. Ordinary-star transfers in regular and new special clusters

Use the same physical old ordinary points and m stars as in the square lower proof, with enlarged H of dimension K+Δ = K+m+1. Same source cell, actual source A pattern \(u_{i,r}=a_r+t_i a_*\) with common t_i for all ordinary mark indices r, one-mark D-rate assignments, B-frame motion \(B_i^u(\tau)=e_i+\tau\beta_u e_{\sigma(i)}\), stationary stars at first, η edge for r0, and later ω motions of stars. All ordinary rank count, source star core/C directions, and star-target/star-star relation formulas are unchanged. There are exactly the same r0+m actual points as before. The old second-order quotient after adding its independent directions is \(\mathcal Q_{e,j}=H/U_{e,j}\) of dimension Δ, with its K vectors using recipient row j and the distinct predecessor σ^{-1}(j), as before.

On a regular size-Δ cluster, retain the previous ordinary-star deleted-row Vandermonde construction with m=Δ−1 stars. It provides independent m directions per receiver row in that cluster (one from each of the m other source rows), leaving one row direction unused. On the special cluster of size n=2m+1, we need only prove independence of all n m ordinary-star columns in its target quotient of dimension n(m+1). Unlike the upper proof, no claim that their image is a direct sum of m-dimensional groups at this special cluster is needed. We will use the regular clusters alone for all the remaining constant directions.

For a special cluster choose local parameters a_i to be all n distinct n-th roots of unity, take \(t_i=z_H+\zeta a_i\) and assigned old source rate \(\lambda_i=a_i^m\ne0\). For the m star B columns in this cluster use \(v_{j,\ell}=a_j^\ell\) with \(\ell=0,\dots,m-1\). In each special cluster \(\zeta\) scales the same actual ordinary-star derivative formula (CΔ) from the upper proof; coupling between different clusters vanishes after multiplying by ζ. At the assigned mark index r, for one of the receiving cells e, construct the following **one-cluster physical H rank witness**. Decompose for this witness \(H=H_1\oplus H_2\), with \(\dim H_1=m+2,\ \dim H_2=K-1\). In H1 set \(w_i=(1,a_i,a_i^2,\ldots,a_i^{m+1})\) by specifying the physical exterior difference \(h^u_{i,r}-h^e_{i,r}=w_i\) at every member i of the special cluster. For each target row j in the same cluster complete its old K directions to \(U_{e,j}=\langle w_j\rangle\oplus H_2\) by freely assigning the other K−1 differences in its list. The old list of row j uses distinct rows j and σ^{-1}(j), with the latter outside the cluster; since σ is bijective, these lists for different j involve disjoint row variable sets. Within each list set its receiver baseline zero and choose remaining source marks to form the prescribed basis. Thus all the assignments for this special cluster's one-matrix witness coexist using the SAME H variables. The actual quotient H/U identifies with \(H_1/\langle w_j\rangle\) and has coordinates
\[
 L_{j,h}(w_i)=a_i^h-a_j^h,\quad h=1,\ldots,m+1.
\]

At the rescaled source derivative coefficient limit, after a nonzero receiver A factor is divided out, the special cluster transfer matrix from n m source columns (i,\ell) to target rows (j,h) has entries
\[
  a_j^\ell \frac{\lambda_i-\lambda_j}{a_i-a_j}(a_i^h-a_j^h)
  \quad(i\ne j,\ 1\le h\le m+1,\ 0\le\ell<m),
\]
with zero diagonal (the physical old exterior direction at own target row). Suppose a linear combination of source columns vanishes with coefficient polynomials \(R_i(z)=\sum_{\ell=0}^{m-1}r_{i,\ell}z^\ell\). For h=1,…,m+1 the divided-difference identity and induction on h imply
\[
 \sum_i (\lambda_i-\lambda_j) R_i(a_j)a_i^s=0,\qquad s=0,\ldots,m .
\]
Indeed the hth divided difference is \(\sum_{u=0}^{h-1}a_i^{h-1-u}a_j^u\) and the earlier moments subtract the terms of lower i-power; the diagonal λ difference is zero. Define \(F_{s,\ell}=\sum_i a_i^s r_{i,\ell}\) (s modulo n). With \(\lambda_i=a_i^m\), the identities at the n roots give
\[
 \sum_{\ell=0}^{m-1} F_{s+m,\ell}z^\ell
   =\sum_{\ell=0}^{m-1}F_{s,\ell}z^{\ell+m}\quad
            \pmod{z^n-1},\qquad 0\le s\le m.
\]
The two exponent sets are disjoint, and all degrees ≤2m−1<n. Hence all \(F_{s,\ell}\) and \(F_{s+m,\ell}\) in those ranges are zero, which covers every frequency 0…2m. The n-point Vandermonde transform is nonsingular, so all r_{i,\ell}=0. This proves full column rank n m.

This explicit special-cluster determinant is a nonzero rational minor on the ACTUAL shared H/A/star parameters. For each assigned receiver and each special cluster the witness may assign H differently; as each determinant is a nonzero polynomial/rational open in the single irreducible parameter space, all hold simultaneously with regular transfer/H rank conditions. A receiver A factor required nonzero at the local limit is generically nonzero, and λ_i here are nonzero (they may repeat; the old one-mark-assigned transfer matrices only need the individual rates nonzero). The source A hyperplanes at actual sufficiently small nonzero ζ have distinct t_i and the same pattern \(a_r+t_i a_*\); all old A exclusions and \(\kappa\) conditions remain nonempty polynomial opens under this pattern, as in the prior proof. No determinant relies on actual colliding t_i.

Therefore at ζ→0 the entire ordinary-star transfer family into each assigned nonstar receiver has rank m b: each regular cluster contributes m per row and each special cluster contributes m times its size, with disjoint cluster support. We emphasize that the special cluster's image need not split into independent m-dim row subspaces, and we do not assume it does.

## 3. Retain all constant-direction proof using only the reserved regular pairs

The previous lower proof counts exactly the new vectors mb + m(K+1) in the source, m p b ordinary-star vectors, mp exterior radial, mp star-target partner derivative and m(m−1) star-star derivatives for one selected receiver. These sum to mS with unchanged S. The central old corrected second-order basis and all source star coordinates are unchanged; the only new feature is the mixed ordinary cluster transfers. We show that this does not change either constant-direction rank proof.

Source star B directions: all b source rows have old quotient of dimension Δ; m source star H directions give mb independent rows if their projections are independent, as before (same individual nonzero minors). No ordinary-star derivative targets the source cell in our assigned graph. Source C direction rank uses receiver source normals annihilating old K lists and its m star H marks, irrespective of ordinary cluster type. Use the ΔR/2 selected reserved-pair rows described in Section 1, to prescribe m(K+1) independent tensor evaluation directions \(v_{j,t}L'_j\) on H modulo star span. Their participating row/predecessor pairs are disjoint, and the identical H complement assignment and independent generic v-minor argument of the previous lower proof gives rank m(K+1). No unused special residual normal is needed.

Nonstar constants: after the ordinary-star transfer, restrict attention in a receiver solely to the selected REGULAR clusters. In each of these the m transfer directions are separated row by row, leaving a one-dimensional residual form \(L'_{e,\ell}\) annihilating the old K list plus m paired-cluster source H differences. Special-cluster derivative columns are supported only in other clusters in the ζ→0 coefficient limit. They cannot affect this regular residual restriction even though their own cokernel need not decompose row-wise. Thus to prove independence of all constant-direction rows modulo the whole ordinary transfer, it suffices to exhibit independence on these selected regular row quotients.

Use one target row from one reserved cluster of each pair; its full cluster plus predecessor row lie in those two clusters, disjoint from the participating sets of all other selected targets. There are at least m(m+1) such targets. Exactly as in the prior proof, for any one receiver the actual old K + new m physical H difference vectors at each selected row can be prescribed to span a chosen hyperplane (all old row/predecessor and m other same-cluster row variables are distinct as required). Hence one can independently prescribe the covector evaluations \(H_t(\ell)=L'_{e,\ell}(h_{*,t})\) at these selected rows. The ordinary-star v coefficients have their generic deleted-row condition in the regular clusters; to witness the separate constant-rank minors their entries may temporarily take the coordinate patterns from the prior proof and then intersect nonempty opens. The actual star exterior functions \(v_{\ell,t}H_t\), star-target functions \(\mu_\ell v_{\ell,t}H_t\), and (in one selected receiver) star-star functions \(v_{\ell,s}H_t\) (s≠t) are identical to the previous proof. Prescribe one selected row \(v=e_s,H=e_t\) for each offdiagonal pair, and two with distinct μ for each diagonal pair. This gives the same nonzero m(m+1), or 2m, square evaluation minor on the regular residual coordinates, independent of all special-cluster transfer images. All such minors and source C ranks are nonempty opens on the common physical mark parameters; their different explicit witnesses are not demanded to coincide.

Thus the original counts mb + m(K+1) + m p b + m p + m p + m(m−1)=mS independent added columns hold with mixed ordinary cluster sizes as well. Use the exact same ζ→η→ω→τ staged limits to account for the missing receiver rate and star-star D-motion corrections; old central and corrected second-order pivots span the old rank, the special/regular ordinary-star rescaled rows remain independent at the limit, and the reserved regular constants prove the remaining rows independent. Actual sufficiently small nonzero parameters give the TRUE lower rank independent, as before.

The companion unrestricted upper theorem gives full rank at the adjacent ceiling under the displayed arithmetic gate. Hence all ranks of this arbitrary-b family are proved. The restriction to square first two dimensions a,a at the lower, one star source and the stated sufficient width threshold remains in force; no multiple-source lower generality is inferred.
