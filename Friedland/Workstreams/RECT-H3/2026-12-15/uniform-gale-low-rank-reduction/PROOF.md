# A generic H3 defect cannot be a line or a pencil

Target: `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3`. This is a uniform reduction of the possible generic obstruction for every strict H3 format, not a proof excluding obstructions of higher rank.

Let (4\le a\le b<c<(a-1)(b-1)), (L=a+b-2), (r=\lceil abc/(L+c)\rceil), (h=r-c) and (E=ab-r). Use the common radial annihilator W and the K_i and Gale map from the established reduction. The pairs and the h-by-r matrix Γ are freely generic. For a Gale relation (F=(F_i)), its rank means (\dim\langle F_i\rangle) as bilinear forms, not the individual matrix rank of (F_i).

**Theorem.** If the generic Gale map has nonzero kernel, its general vector has rank $p\ge3$. More precisely, if (k) is the common individual matrix rank of that generic vector's forms, then
$$
k(L-k)\ge r,qquad
p\bigl(k(a+b-k)+c-p\bigr)>2rk.                         \tag{1}
$$
These inequalities reduce the possible generic obstruction uniformly for every strict H3 format. They do not exclude all higher ranks.

## 1. Generic symmetry, support and rank one

On the nonempty open of maximal Gale rank, with W and the K_i of their generic dimensions, the right kernels are a vector bundle on an irreducible base. If the fiber is nonzero, its total space is irreducible. All label permutations act on it (permute both the pairs and the columns of Γ). Since some F_i is not identically zero, every F_i is nonzero for the general element. Likewise if its rank is p, every p of the F_i are independent for the general element: some p are independent, and any fixed p-label set is equivalent by permutation. These are finitely many openness statements, not a genericity claim about every possible relation.

Rank one is therefore impossible, since the common nonzero form would separately kill all input factors. The stronger nonsymmetric statement also holds: for an MDS matrix Γ every nonzero codeword has support at least h+1. Thus a rank-one relation would require D(h+1)>0. If h+1≥a this fails by the row span. Otherwise, E≤L+hL/c from the critical count, while ((h+1)(L-h)-L=h(L-h-1)\ge hL/c), since L/c<2 and h≤a−2. So the generic dimension D(h+1) is zero even on that support.

## 2. Uniform rank incidence, using actual pairs

On the same irreducible kernel bundle the generic individual ranks of the F_i agree, by label symmetry; call the common rank k. Each F_i factors through the quotients by its own first and second factors, of sizes a−1 and b−1. In these quotients the other r−1 radial pairs are freely generic. The projective rank-at-most-k variety has dimension k(L−k)−1 there, and each rank-one pair costs one equation on each fixed nonzero matrix. Thus if F_i≠0 generically, k(L−k)≥r. In particular k≥2, since r≥a+b−1>L−1.

For the incidence of rank-p tuples with all individual ranks k, choose some p labelled F_i which are independent as the **actual** basis matrices. This costs at most p·k(a+b−k) parameters. The remaining r−p forms are linear combinations of them; allow arbitrary p coefficients each, then divide all F_i by common nonzero scale. For fixed F_i, its two annihilator conditions cost 2k independent parameters on the actual pair (x_i,y_i); ignoring the remaining radial equations is safe for an upper bound. For fixed rank-p tuple, ΓF=0 imposes hp independent equations on the entries of Γ. The incidence therefore has dimension relative to the full parameter space of pairs and Γ at most
$$
p\bigl(k(a+b-k)+r-p\bigr)-1-2rk-hp
=p\bigl(k(a+b-k)+c-p\bigr)-2rk-1 .
$$
A negative bound prevents dominance. This proves the second inequality of (1), without using an arbitrary model for the K_i. There is no GL(p) quotient applied to bases required to have rank k; the subtraction of p² is from counting only r−p further coefficient vectors.

## 3. The rank-two inequality fails in every H3 format

First $r\ge a+b-1$. It suffices to evaluate at c=b+1 by monotonicity of the unrounded expression. At fixed b and $4\le a\le b$ its derivative with respect to a is at least (b(b+1)(2b-1)/(3b-1)^2>1). The inequality is already strict at a=4, since (2b^2-5b-9>0) for b≥4.

For b≥7, the concave function (2abc/(L+c)-c-2L) is nonnegative at both endpoints of the strict range $b+1\le c\le ab-L-2$. At the left endpoint this follows from the numerator
$$
2ab(b+1)-(2a+3b-3)(a+2b-1),
$$
concave in a and positive at a=4 and a=b, where it is (2b^2-11b-15) and (2b^3-13b^2+14b-3), respectively. At the right endpoint the function is (ab-3L-2+4c/(ab-2)), nonnegative because its first term is ((a-3)(b-3)-5), nonnegative except possibly at (4,7), where the ratio exceeds one. Thus $2r\ge2L+c$. For the remaining six (a,b) pairs, the positive deficits (2L+c-2r) are:
$$
(4,4,5):1,quad(4,4,6):2,quad(4,4,7):1,quad(4,5,7):1.
$$
These are elementary ceiling evaluations for c between b+1 and ((a-1)(b-1)-1); all other deficits on those pairs are nonpositive.

In particular **$2r\ge 2L+c-2$ for every strict H3 format**. Since $r\ge a+b-1$, the expression (k(r-a-b+k)) increases for integers k≥2 and is therefore at least (2(r-a-b+2)=2r-2L\ge c-2). This contradicts (1) at p=2. Together with §1 this proves the uniform exclusion of generic defects of ranks one and two. The residual task is to exclude the higher ranks satisfying (1), or to construct full-rank tangents by a different method.

[Original target](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3). The proof concerns the general vector in a hypothetical generic kernel; special vectors in a higher-dimensional hypothetical kernel are not claimed to have the same rank.

No Lean or official submission.
