# Rank four is not a generic Gale obstruction

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Over C, for *every* strict H3 format, a hypothetical nonzero generic Gale kernel has general element of rank at least five. Here rank is the dimension of the span of the matrix components, not one component's matrix rank. This does not exclude ranks five and higher.

Use [the rank-one to rank-three reduction](../uniform-gale-low-rank-reduction/LEDGER.md) and its notation, with S=a+b, L=S−2, r=ceil(abc/(L+c)), h=r−c. At a hypothetical generic rank-four kernel vector, all components F_i have the same matrix rank k, every four are independent, and 2≤k≤a−1, r≤k(L−k). These follow from permutation symmetry of the irreducible generic kernel bundle and the actual own-pair radial bound. We split by whether the four-plane P spanned by the components is contained in the matrices of rank at most k. [CONTAINED.md](CONTAINED.md) excludes the contained case symbolically, for every format.

## 1. Incidence in the noncontained branch

Write $m=k(S-k)$ and
$$
v=4(m+c-4)-2rk,\qquad
\delta=\max\{0,k(a-k)-\left\lfloor\max(0,a+k-b)^2/4\right\rfloor\}.
$$
Choose F_1,...,F_4 as the actual labelled basis, costing at most 4m; each other label needs four coefficients. Remove one common projective scale; the Gale matrix costs 4h conditions and the marked left/right kernel conditions cost 2kr on the genuine pairs. This gives relative incidence dimension at most v−1 before the following savings.

Let ℓ be the dimension of the restriction of P to the product of the left/right kernels of F_i, independent of i by generic symmetry; 0≤ℓ≤3. In a coordinate normalization at F_i this restriction is the space of lower-right blocks. Differentials of the (k+1)-minors identify this block space, so their restriction to P has differential rank ℓ at that rank-k point. Each of labels 5,...,r therefore costs at least max(1,ℓ) coefficient parameters: for ℓ≥1 use the local rank of these equations; for ℓ=0 one nonzero minor polynomial on P suffices. These counts are on the rank-k stratum and do not assume smoothness of the entire rank locus in P.

For ℓ>0, once the array is fixed, at least one independent scalar radial condition remains on each actual pair in its left/right kernel product. Hence there is an additional saving r. If k=a−1, the left kernel is a line, and the restrictions become ℓ independent linear conditions on the right input after its nonzero left factor is fixed; the saving is then ℓr.

On basis parameters there is a saving $(3-\ell)\max(0,\delta-\ell)$. Indeed for a rank-k matrix written as UV^t with full column rank factors, a prescribed complementary block is U₀V₀^t. If U₀ has rank j, its rank condition costs (a−k−j)(k−j) parameters, and the equation on V₀ costs (b−k)j or is inconsistent. Relaxing the possible integer j gives the lower bound δ on the sum, by the quadratic j²+(b−a−k)j+k(a−k). The free GL(k) factorization action has constant dimension k². Choose ℓ of F_2,F_3,F_4 supplying a basis of the lower blocks relative to F_1. Each other complementary block can be specified by ℓ coefficients, and therefore gives the claimed saving. All basis, other-label and actual-pair savings are sequential, rather than repeated costs on the same variable.

If k=2 and ℓ=0, the noncontained branch is impossible. Each cubic minor on P has zero differential at every labelled F_i (all complementary-block restrictions vanish). On the four coordinate projective points F_1,...,F_4 this forces any such cubic to be square-free. At the fifth point all four coordinates are nonzero by full spark. For the four square-free monomial values there, the four partial derivatives after multiplication by the respective variables give the invertible matrix J−I (J has all entries one). Thus all coefficients are zero, contrary to noncontainment.

## 2. Extra basis saving for a=4,k=3

The four left-kernel lines of the labelled basis are independent, so normalize them to coordinate axes, spending the 12 projective parameters of those lines. There are 12 row vectors v_ij=x_i^tF_j, i≠j, each in C^b. Each vertex j has three independent incoming vectors, and all its incoming and outgoing vectors together span a (3+ℓ)-plane: the incoming ones span the row space, and the only new directions are measured by the restriction to the two kernels.

Expose vertices j=1,...,4 in order. At vertex j the exposed incident vectors include j−1 independent incoming ones. Its 2(4−j) new vectors can only enlarge the existing space to dimension 3+ℓ. The ordinary rectangular dimension count in the quotient by the exposed span charges at least
$$
 [2(4-j)-(3+\ell)+j-1]_+\, [b-(3+\ell)]
$$
on the new variables. Previously exposed rank may exceed j−1; that can only increase this cost. Compare to the unrestricted labelled rank-three matrix dimension: the 12 projective normals and 12 row vectors give exactly 4·3(b+1) parameters. The extra count thus gives alternative basis savings 6(b−3) for ℓ=0 and 3(b−4) for ℓ=1. Take the larger of this and the §1 basis saving, not their sum. Cases ℓ>b−3 are impossible here.

## 3. Symbolic elimination of all unbounded ranges

The positive test for a stratum would be v greater than the total savings. We now eliminate whole unbounded ranges symbolically.

### a≥6, k≥3

Here r>a²/3 and δ≤a²/4, so r≥δ+3. For any ℓ the savings of §1 are at least r−4+3δ: this is the ℓ=0 bound; for ℓ=1,2,3 substitute (r−4)ℓ+r+(3−ℓ)max(0,δ−ℓ) and use r≥δ+3. Also δ≥k(a−k)−k²/4. The surplus over v is at least
$$
(2k+1)r-4c-k(a+4b)+k^2/4+12.
$$
It increases in k≥3 because 2r≥a+4b. For the latter inequality, at c=b+1 the numerator of 2abc/(L+c)−(a+4b−1) is 2ab(b+1)−(a+4b−1)(a+2b−1); its derivative in a is at least 2b²−6b+2, and its value at a=6 is 4b²−18b−25>0, for b≥6. Round and use monotonicity in c.

At k=3 it remains to show 7r−4c−3a−12b+57/4≥0. Replace r by its unrounded quotient; the function is concave in c. At c=b+1, multiply by 4(a+2b−1) and write x=a−6,t=b−a. The numerator becomes
$$
1+823x+304x^2+28x^3+(266+356x+56x^2)t+(40+28x)t^2>0.
$$
At c=U=ab−a−b the value is 3ab−6a−15b+14U/(ab−2)+57/4>0: the first three terms are at least −18 for b≥a≥6 and 2U>ab−2. This covers the full interval.

### k=2

If a=4, r≤2b by the marked-pair bound. At c=b+1, the unrounded quotient is 2b−2b/(2b+3)>2b−1, hence r=2b and the [published all-axis divisibility theorem](../all-axis-budget-and-uneven-benchmark/PROOF.md) already proves H3.

For a≥5, the following uniform arithmetic bound is useful:
$$
2r-c\ \ge\ (a-1)b-1-a(a-3)/2 .
$$
For the unrounded expression this follows by concavity: at b+1 its value is (a−1)b−1−ab(a−3)/(2b+a−1); at U it exceeds ab−a−b+2, which is at least the displayed bound. Combine r≤2(a+b−4) and c≥b+1 to find $(a-4)b\le(a^2+5a-32)/2$. Since b≥a, necessarily 5≤a≤9, and substitution gives b≤9. This is a proved finite bound, not a dimension cutoff chosen by testing.

### a=4,k=3

For b≥10, r≤3(b−1) forces c≤3b−6: at 3b−5 the unrounded count already exceeds 3b−3 because the numerator of the difference is b−9. Concavity gives $6r-4c\ge6b+2$ on [b+1,3b−6]; at the lower endpoint the unrounded value is $(b+1)(16b-12)/(2b+3)>6b+2$, and at the upper it is $6b+6-18/(b-1)\ge6b+2$. Thus v≤6b−6. We have r≥2b as previously. At ℓ=0 the savings are at least r−4+6(b−3)≥6b−6. At ℓ=1 they are at least 2r−4+3(b−4)≥6b−6. At ℓ≥2 they are at least 4r−8≥6b−6. Only b≤9 remains.

### a=5,k=3 or 4

For k=3 one has r≤3b and c≤(3b+9)/2. On [b+1,(3b+9)/2], the convex unrounded upper bound on v−(r−4) has endpoint values $(b+1)(64-3b)/(2b+4)$ and $30-3b$. Both are nonpositive when b≥22. Thus even the coefficient saving r−4 suffices for all ℓ. For k=4 and b≥9, the uniform bound above gives 2r−c≥4b−6, hence v≤24. Here δ=4 and r≥2b, so r≥δ+3; the savings at every ℓ are at least r−4+3δ=r+8≥24. This completes the symbolic cutoff.

## 4. Exact closure of the finite residual list

The remaining a,b,k ranges are those just proved. [check.py](check.py) enumerates their strict c interval by exact integer arithmetic, applies r≤k(L−k), the §1–2 savings and the established all-axis and [denominator-three](../three-slice-exact-dependent-packets/PROOF.md) theorems. It returns exactly seven formats: (4,4,7), (4,5,8), (4,6,13), (5,5,6), (5,5,7), (5,5,8), (5,5,10).

For each it constructs every column of the genuine tangent Jacobian from a single set of seeded integral factor triples, then performs exact elimination modulo each of 1009 and 1013. All seven have rank abc in both fields; see [check.log](check.log). A nonzero determinant modulo a prime is a nonzero integer determinant for the lifted integer factors, hence a characteristic-zero witness. Its nonzero polynomial of degree at most 2abc also admits the required bounded integer specialization. The certificates verify only the seven residual inputs to this symbolic exclusion; they are not empirical evidence used to extrapolate to large formats.

Thus neither the contained nor noncontained branch of a generic rank-four obstruction is possible in any strict H3 format. This rules out rank four in addition to the previous ranks one through three. No claim of an all-rank exclusion, Lean verification, or official submission.
