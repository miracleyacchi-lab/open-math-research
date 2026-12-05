# Dual polynomial module and universal collision lower bound

Target: Arxiv.0805.3777.isGenericRank_of_le_critical. Work over C. Use the actual V,N_i, K=ab-r,s=a+b-2 and module M from global-polynomial-module (cb71935860f3159c8f6da357482637c8e1c0f16c). Assume critical expected r, generic shared x_i,y_i, distinct nodes. This is a partial mathematical result, not full conjecture or Lean validation.

## Duality
Let p=prod(t-t_i), T_i=N_i^ann in V*, and M'={F in V*[t]: F(t_i) in T_i}. For polynomial column-reduced basis matrix P of M with column degrees lambda_j, p P^{-T} is polynomial: p V[t] subset M implies p P^{-1} polynomial. Its columns belong to M' since pairing with all M is divisible by p and evaluation M(t_i)=N_i (Lagrange). Conversely F in M' implies P^T F divisible by p, so columns of Q=p P^{-T} form a basis of M'. Writing P=(L+O(t^-1)) diag(t^lambda_j) at infinity, L invertible, gives Q=(L^-T+O(t^-1)) diag(t^(r-lambda_j)). Thus Q is column-reduced with degrees r-lambda_j. The dual Hilbert function at width h is sum [h-r+lambda_j]_+. At h=r-c this is sum [lambda_j-c]_+ = rs-Kc+delta_curve(c). In particular perfect budget requires vanishing on both sides. This is exact for shared factors, not arbitrary generic subspaces.

## Collision lower bound
For any subset I of k marks, 1<=k<=min(a,b), generic shared factors give
dim intersection_(i in I) N_i = max(0,(a-k)(b-k)-(r-k)).
Indeed the k x and y vectors are independently linearly independent; after quotient by their spans, the remaining r-k rank-one scalar constraints are generic and independent up to ambient dimension, witnessed by matrix units. Simultaneously for every subset by a finite product of nonzero minors. Define k0=min{k in [1,a]:(a-k)(b-k)<=r-k}, which exists since r>=a. Set g=floor(r/k0). Partition g*k0 marks into g disjoint groups of k0. Specialize nodes in each group to the same tau_j, with g distinct tau_j; any H of degree<g satisfying all specialized conditions has H(tau_j)=0 because group intersection is zero. Hence H=0. The linear coefficient matrix has a nonzero maximal minor at collision, so remains injective on a nonempty open of pairwise distinct nodes, jointly generic actual shared factors. Consequently min lambda >= floor(r/k0). Combine with prior bound floor(r/a)+floor(r/b). All widths c<=max of these bounds are full at this r. This need not reach expected critical width.

For a=b=n and r=ceil(n^3/(3n-2)), k0/n ->1-1/sqrt(3), and g/n -> (3+sqrt(3))/6 =0.788675..., compared to prior bound 2/3; still <1. This asymptotic is a comparison of bounds, not a new solved cubic family (cubic is known).

General subset exact dimensions also imply dim sum_(i in I) T_i=K-max(0,(a-k)(b-k)-(r-k)). For k>=a intersection zero. These are cut dimensions, not a sufficient general rank criterion.

## Status
No complete proof, no finite extrapolation, no Lean or numerical audit in this session. Full old archive and literature not independently audited; consulted ledger excerpts, pinned polynomial proof, Friedland original abstract and formal target. Prior work on Gale duality may overlap; novelty not asserted. Remaining: exploit actual noncoincident nodes and coupled conditions to achieve min lambda>=c or prove unrestricted full rank.
