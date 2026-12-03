# Friedland: arbitrary-format global marginal coefficients

2026-12-03. Partial research, not a complete proof or a priority claim. No GitHub communication. The mathematical results below do not depend on the preceding conditional local routing or Hessian proofs. The audit of the preceding Hessian method in section 5 does not assert that those earlier proofs have all been independently formalized.

## 1. Exact setup (no divisibility restrictions)

Let a,b,c,r be positive integers, E=[a]×[b]×[c], N=abc, d=a+b+c−2. For each cell e=(i,j,k), let its incidence column be e_i⊕e_j⊕e_k in Q^(a+b+c). Delete the first row of the second and third parts; call the resulting d×N matrix D. The omitted rows are recovered using the equality of the sums of the three parts. The columns at one fixed cell and the cells obtained by changing only one coordinate are d independent columns: subtract the fixed column to get the coordinate differences. Consequently D has rank d over any field, and represents the same column matroid as the unreduced incidence matrix.

On the dense torus of rank-one parameters, put w_(g,e)=x_(g,i)y_(g,j)z_(g,k). Multiplying a derivative row by the corresponding nonzero factor coordinate gives the logarithmic Jacobian, whose transpose convention is fixed here as

    Jlog = vertical stack over g of D diag(w_g).

The two omitted rows per group are precisely the row-sum relations. Its generic rank over C is the dimension of the sum of r affine Segre tangent spaces, by the characteristic-zero differential rank theorem. Thus at r=ceil(N/d), column rank N is equivalent to the predicted generic rank. The Friedland problem concerns 3≤a≤b≤c≤(a−1)(b−1), excluding (3,2p+1,2p+1).

## 2. Every independent allocation of sizes is possible: the support problem is completely solved

The incidence matroid M is transitive under S_a×S_b×S_c. Fix a basis B, uniformly permute it by this finite group. Every cell belongs to the resulting basis with probability d/N. For any subset S⊂E, the intersection with any such basis is independent, hence

    rank_M(S) ≥ E[|S∩gB|] = d |S|/N.                         (1)

For ANY prescribed nonnegative integer capacities k_g≤d with sum k_g=N, truncate the same matroid to rank k_g. Its rank on S is min(k_g,rank_M(S)), which is ≥ k_g|S|/N: if rank_M(S)≥k_g this follows from |S|≤N, and otherwise from (1) and k_g≤d. Summing gives the matroid partition inequality for EVERY subset S. By Edmonds' matroid union/partition theorem, there is a disjoint partition E=⊔ B_g with each B_g independent and |B_g|≤k_g. Since sizes sum to N, all quotas are achieved. This proof works over any field, since the incidence basis and transitive group do.

More generally, for r arbitrary, the rank of the union of r copies of M is min(N,rd): the union rank formula is min_S(N−|S|+r rank_M(S)), which by (1) is at least min(N,rd), and the opposite inequality is immediate. It follows that if the cell weights w_(g,e) are artificially made INDEPENDENT, the stacked matrix has generic rank exactly min(N,rd): specialize w_(g,e) to 1 for cells assigned to g and 0 elsewhere, using disjoint independent sets of total size min(N,rd). This specialization is **not** generally a rank-one factorization. The true structured matrix can have lower rank. In particular the known (3,3,3;r=4) and (3,5,5;r=7) exceptions have full support allocation despite actual deficiency. No proof may replace the structured w by independent cell weights.

## 3. Exact signed marginal formula: the remaining global problem

Choose row subsets R_g of D, |R_g|=k_g, sum k_g=N. For a labeled cell partition E=⊔B_g of these sizes, write m_g^A(i)=|{(i,j,k)∈B_g}|, and similarly m_g^B(j),m_g^C(k). Let m be the collection of all three margins for all groups. Within each B_g order cells by a fixed lexicographic order; concatenate in group order. Let ε(B) be the sign of this permutation of E.

Expansion of the corresponding N×N minor by row blocks gives the coefficient of the monomial with margins m:

    C_R(m) = sum_{partitions B with margins m}
                 ε(B) prod_g det(D[R_g,B_g]).               (2)

Proof: the generalized Laplace expansion first chooses disjoint sets of columns for each row block. Each term is the sign of the concatenated column list times the product of the corresponding block determinants. Column scaling factors out prod_(g,e∈B_g) w_(g,e), which equals the monomial of precisely those margins. Collect identical monomials. Distinct margins give distinct formal monomials. This identity is over Z, with integer signed minors (NOT just signs or unsigned counts).

For rd≥N, the original structured matrix has generic full column rank IF AND ONLY IF there are row subsets R and a margin array m with C_R(m)≠0. This exact condition includes all rounds of cancellation; no local grouping assumption, rank divisibility, or Hessian rank cutoff is needed. Section 2 guarantees at least one nonzero summand, but does NOT prove any C_R(m)≠0. In perfect formats rd=N the R_g must all be the full rows; only the margins remain to be selected. For odd d in a perfect format, if two groups have the same margins then the corresponding coefficient vanishes: swap the two sets of cells, the product of block minors and the monomial stay the same, while the sign changes by (−1)^(d*d)=−1. No fixed partition exists under this swap (the disjoint groups are nonempty). This is one exact obstruction to some candidate coefficients, not an obstruction to all possible choices.

### A stronger sufficient certificate than an unweighted allocation

For a proposed B with invertible D[R_g,B_g], choose integer additive costs c_g(i,j,k)=α_gi+β_gj+γ_gk and integer prices p_e common to the groups. Suppose for every g and every valid single-element basis exchange f∈B_g, e∉B_g, the strict inequality

    c_g(e)+p_e > c_g(f)+p_f                                  (3)

holds, where validity means det(D[R_g,B_g−f+e])≠0. Then B_g is the unique minimum-cost basis in the row-selected matroid. For a different basis B'_g, the change-of-basis coordinates of the new elements in the removed elements form an invertible submatrix. Its nonzero determinant gives a bijection of new to removed elements with each paired single exchange valid. Summing (3) proves strict increase. For any other labeled partition with nonzero block determinants the total adjusted cost is strictly larger, but the sum of common prices is fixed; a partition with the same margins has the same additive cost. Therefore (2) consists of exactly one nonzero summand and is nonzero. The ordinary coherent/tropical partition certificate is a special case (each cell has a strictly preferred owner under additive scores and group constants). Related prior method: Draisma, arXiv:math/0605345. The exchange criterion is stated here as an elementary sufficient test, not claimed to be a new literature theorem or to hold for all critical formats.

For the full conjecture it remains to find C_R(m)≠0 for every nonexceptional critical format, or to prove the expected rank by another method. Neither a partition theorem nor an inequality on the number of rows settles that. Explicit enumeration shows nontrivial cancellation: in the known deficient 3×3×3 example, one selected margin fiber has 51,217 nonzero summands (25,886 positive, 25,331 negative), yet their signed integer sum is 0. Unequal positive/negative term counts do not suffice, because determinant magnitudes differ (max 36 in that fiber). Even nondefective formats have some zero coefficients. Checking a single fiber cannot establish defectivity.

## 4. Uniform deterministic rank configuration (per-format decision, NOT an all-format proof)

One can remove the existential quantifier over generic coordinate choices for every specified a,b,c,r. On the dense torus, diagonal changes of bases in the three factors normalize the first point to all ones. Independent point rescalings normalize the first coordinate in each factor of every remaining point to one. All these transformations preserve the rank of the tangent span. The resulting free variables number M=(r−1)(a+b+c−3), say v_0,...,v_(M−1). Any minor of the normalized log Jacobian is an integer polynomial in these variables, with degree in each variable ≤d (each group has d rows, and each entry contributes at most one factor of each variable), and sum of absolute values of coefficients ≤N! (Leibniz expansion, at most N! terms with coefficients ±1). Define

    B=N!+2,
    v_j=B^((d+1)^j).

The Kronecker substitution maps distinct monomials to distinct base-B powers because the variable exponents are between 0 and d. If a polynomial is nonzero, its highest power has absolute contribution at least B^L. All smaller powers combined have absolute contribution ≤N! B^(L−1)<B^L for L≥1 (constant case immediate). Thus every minor is nonzero at this SINGLE integer point if and only if it is not the zero polynomial. The resulting explicit tangent matrix attains the true generic rank simultaneously for all minors, for every specified positive a,b,c,r. The same conclusion follows from deterministic finite grids (each coordinate in {1,...,d+1}) and polynomial interpolation, though those use many configurations.

This is a mathematical finite decision method, not a practical uniform computation: the explicit integers are enormous. It does not establish that this rank is N for every target format. One possible uniform proof obligation is to establish rank N of the explicit matrix at the expected r, but that is genuinely unresolved. `universal.py` has a bit-size guard for the executable demo; the guard is not in the theorem. No finite-field zero is used to infer a characteristic-zero zero.

## 5. Why the preceding compatible-Hessian bound cannot close the general perfect case

The preceding research's last-term bridge remains conditional. For a perfect format rd=N, at r−1 the residual dimension is at least d. To rule out a hypothetical corank one with an independent (r−1)-span, p_r=d−1 would need to be excluded. Consider the previously studied perfect family a=b=2k,c=4k−2,r=2k²,k≥2, d=8k−4. The Hessian block dimensions are (2k−1,2k−1,4k−3), sum D0=d−1. At h=d−2=D0−1 the t_i=min(d_i,floor(h/2)) of the earlier B(h) formula equal d_i, so

    B(h)=sum_{i<j}d_i d_j−1=20k²−24k+6.

A zero-diagonal-block matrix of this rank exists: set the A-B block to zero and pair a full-rank C block with the A+B block. The previous stronger necessary condition was B_≤h>3(r−t)+(t−1)(a+b+c−3t). Its right side is bounded even over all real t by

    6k²−8k+2+(8k−2)²/12=(34k²−32k+7)/3,

which is strictly below B(h) for k≥2 (difference times 3 is 26k²−40k+11>0). Therefore that inequality is satisfied, not contradicted, for the hypothetical one-dimensional defect, regardless of which permitted t is chosen. This is a limitation of that particular bound, even on a known/provable family, not a proof of actual defect. It motivates attacking the global coefficient cancellation instead of repeatedly strengthening small-corank conditions.

## 6. Actual execution and limitations

- `python verify.py general`: eight formats (3×3×3,3×5×5,4×4×4,4×4×6,4×5×6,5×6×6,5×8×9,7×8×9) all obtained balanced independent partitions, with exact Bareiss nonzero block minors. Structured rank over GF(1009) and GF(1013) was N for six formats and N−1 for the two known defective ones. Existing results, not new solved formats. No modular deficiency alone proves complex deficiency.
- `python verify.py coeff`: exact integer sum (2) for 16 margin fibers of four small formats; 10 nonzero, 6 zero. The four 3×3×3 fibers have 8,676, 2,840, 51,217 and 1,660 nonzero summands, respectively; all cancel. The first attempt including 3×3×4 timed out; that case was removed from the completed coefficient enumeration, not counted. `coefficient_witnesses.json` records partitions, rows, margins, enumerated counts, signs and exact values.
- `python audit.py`: independent Leibniz recursion for the eight 2×2×2 and 2×2×3 coefficients; all agree. 4,352 subset-density regression checks on two tiny incidence matroids, and 10,000 arithmetic checks of section 5. General proofs do not depend on these ranges.
- `python search.py`: 1,200 randomized assignment-score trials each on 3×3×3,3×3×4,4×4×4,4×4×6,5×6×6. None produced a full-rank coherent partition; best observed sum ranks 26/27,33/36,56/64,76/96,131/180. This is a failed finite heuristic, not an impossibility theorem. `python exchange.py`: eight partitions each on six small formats; strict exchange certificate only for 2×2×2. Its saved integer weights were checked against all rational exchanges, then independent exact coefficient enumeration and Leibniz recursion found exactly one nonzero summand, coefficient +1. Floating LP only searched for the integer certificate, not used as a mathematical proof. No claim that all other shapes lack such certificates.
- `python universal.py`: five small exact integer rank checks, all matched the known ranks. Large 3×3×3 at r4 skipped by size guard; no claim of computing the explicit giant integers for it.
- Lean: `GlobalMarginsArithmetic.lean` is five supplemental arithmetic candidate lemmas. `bash check_lean.sh` returned 127, lake absent. No Lean compilation or formal proof of the matroid, Laplace, dominance or full Friedland steps. No sorry/admit or added axioms in the candidate file. Do not submit as proof of the conjecture.

## Sources and next objective

Friedland, arXiv:0805.3777, doi:10.1016/j.laa.2011.05.008. FormalConjectures: https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ ; original open task https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical . Edmonds, Minimum partition of a matroid into independent subsets, 1965, https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p67_A1b.pdf ; matroid union rank formula e.g. Schrijver, Combinatorial Optimization, Chapter 42. Draisma, A tropical approach to secant dimensions, arXiv:math/0605345. Prior compatible Hessians note in the preceding local package. Literature novelty not established.

The all-dimensional support theorem is established, the cancellation identity and deterministic configuration are exact, but proving a nonzero signed coefficient uniformly for the nonexceptional critical formats remains open. Do not interpret a finite scan, a relaxed incidence matrix, or an equivalent condition as the complete proof. No repository operation or official submission was performed.
