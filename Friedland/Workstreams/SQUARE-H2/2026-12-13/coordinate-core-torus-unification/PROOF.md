# Coordinate-core torus unification: 25 of the 49 small-odd anchors

## Status
Mathematical proof via exact modular certificates for 25 distinct previously identified anchor formats, not 25 new formats and not 25 Lean-verified results. A single generic torus construction replaces many unrelated finite inputs. All 25 base border matrices, all 25 residual ranks, and all 691 small column-group ranks were actually checked in JS with exact F_1009 arithmetic; all passed. Python independent reproducer is provided (not executed in this session at initial publication). No external rank oracle is assumed in a future Lean proof. No official submission; preserve all old proof sources.

Sources pinned at c7ec6a3073390587bcde6a8c195b6218b81ddfbc:
- ResearchVerification/Friedland/SquareH2/SmallOddAnchorDispatch.lean (49 widths);
- ResearchVerification/Friedland/SquareH2/HeadCoreSupport.lean, HeadCoreFactorPort.lean (literal restrictions);
- Friedland/Research/2026-12-07/odd-hyperplane-eleven-thirteen-closure/thirteen_closure/PROOF.md section 4 (original 13,258 torus leading-term argument);
- Friedland/Workstreams/SQUARE-H2/2026-12-13/universal-two-head-cross/PROOF.md (new universal cross construction).
This extends the existing torus idea to 25 formats by systematic core selection and generic cross gluing; not a claim of originality of the torus lemma itself.

## General theorem

Let a>=2, h>=1, q>=1, 0<=k<=min(a,h), m=2q+h, r=aq+k. Work over C. Decompose each long space into a common h-dimensional core and q private heads of dimension 2. Fix k mixed coordinate marks (e_t,e_t,e_t), 0<=t<k, all supported on the core. Each head has a independently parametrized pure points in the first space and that head plus core in each long space. The mark tangent equations kill all core coordinates for which at least two indices equal the same t<k. The k coordinate tangent supports are pairwise disjoint: satisfying two such conditions would need four coordinate equalities on three indices, forcing a shared coordinate to take different values. Each support has a+2h-2 entries. The active core I therefore has size N=a*h^2-k*(a+2h-2).

Let B be the local border matrix, with 4a(h+1) columns, of all three actual tangent arms of the a pure points and all four head-direction arms of each fixed mark. Let C be the same matrix's columns on I. Suppose over a field F_p an actual base tuple gives B full column rank and d independent rows S in the residual image, meaning every row of [0|S] is a linear combination of rows of [B|C]. Choose nonnegative integer coordinate weights A_i,Y_j,Z_l, with distinct w(i,j,l)=A_i+Y_j+Z_l on I. Order I by w. Suppose each consecutive group of d columns (last group of size <=d) of S has full column rank. Suppose q*d>=N. Then the original r-point tangent map is surjective over C.

Proof: the modular border minor is nonzero integrally. Choose the same pivot rows to eliminate B over Q; the rational residuals reduce modulo p to the modular residual space since the pivot minor is invertible modulo p. Lift the d row combinations from the residual space to Q with denominators prime to p. Thus their group ranks lift to Q. Equivalently, all certificates can be expressed over the localization of Z at p: use the inverse of the chosen B pivot minor to eliminate every border component, and lift the modular linear combinations of those eliminated rows. This preserves every checked minor.

For any nonzero lambda, scale the three factors by diagonal transformations with weights A,Y,Z and zero weight on the two head coordinates. This preserves the mixed coordinate marks projectively and their head-row spans, so the local equations are R(lambda)[B|C]D(lambda) with invertible row and column diagonal factors. Thus border injectivity holds for every nonzero lambda, and the actual residual equations on the same active core are S diag(lambda^w). In head b choose lambda=t^b, b=0,...,q-1, where t is an indeterminate. Let n=ceil(N/d)<=q. Retain all d rows in the first n-1 heads and enough independent rows in the last head to give a square N-by-N matrix; choose the latter using full column rank of the last group. Expanding the determinant by row blocks, the maximum possible exponent of t is obtained uniquely at the level of column allocations by giving the smallest d weights to head 0, the next d to head 1, etc. Indeed, any inverted pair of allocated weights belonging to different heads can be swapped to increase the exponent by the positive product of their weight difference and their head-index difference. Within each row block, the sum over permutations is exactly its group minor. Thus the leading coefficient is, up to sign, the product of the nonzero group determinants. The determinant is not the zero polynomial. Specialize t to a nonzero complex value outside its finite root set. If extra heads remain, take any nonzero torus values. All shared-core unknowns vanish by the stacked residual constraints; all border variables then vanish by B injectivity.

For each ordered pair of distinct heads the universal width-two cyclic cross theorem gives a nonzero determinant polynomial, independent of the covered specialization. All factors vary in the same affine parameter space of independent pure tuples with fixed marks. The covered-rank minor and every cross determinant therefore have nonzero product, giving a common actual tuple over C. The original conormal restriction/gluing theorem now gives full tangent span. This proves BoundedSquare a m whenever r=ceil(am^2/(a+2m-2)), using the existing bounded-grid nonzero-minor lemma, with the fixed factors before forall T. No added point or rank hypothesis beyond the verified finite certificates.

## Actual profile checks

For each of the 25 profiles below, the exact r count, q*d>=N, border rank, residual rank d=a*(a-2h-2)+4k, and every consecutive group rank were verified. The local matrix has a*(a+2(h+2))+4k rows and 4a(h+1)+N columns. The check drops the already-zero core coordinates before elimination. It checks actual derivative rows, not an abstract randomly generated residual matrix. Base entries are generated from a frozen 32-bit LCG seed for each case; seeds are compact descriptions of specific witnesses, not assumptions of randomness. Use weights (h^2*i,h*j,l) except (9,28), where the recorded additive weights are used. All 25 base coefficient tuples passed on the first sampled tuple; (9,28) needed an alternate coordinate weight ordering, which is fixed in the audit.

| a | m | h | q | k | d | N | Group checks |
|---:|---:|---:|---:|---:|---:|---:|---:|
|9|9|3|3|3|21|42|2|
|9|11|3|4|2|17|55|4|
|9|15|3|6|1|13|68|6|
|9|21|3|9|0|9|81|9|
|9|28|4|12|4|7|84|12|
|9|70|4|33|3|3|99|33|
|11|12|4|4|4|27|108|4|
|11|16|4|6|3|23|125|6|
|11|20|4|8|2|19|142|8|
|11|26|4|11|1|15|159|11|
|11|36|4|16|0|11|176|16|
|11|45|5|20|5|9|180|20|
|11|85|5|40|4|5|199|40|
|11|441|5|218|3|1|218|218|
|13|14|4|5|1|43|189|5|
|13|16|4|6|0|39|208|6|
|13|19|5|7|5|33|220|7|
|13|23|5|9|4|29|241|9|
|13|27|5|11|3|25|262|11|
|13|33|5|14|2|21|283|14|
|13|41|5|18|1|17|304|18|
|13|55|5|25|0|13|325|25|
|13|66|6|30|6|11|330|30|
|13|108|6|51|5|7|353|51|
|13|258|6|126|4|3|376|126|

Across the new constructions there are 692 heads, but only 25 distinct base local eliminations, and 691 group checks with at most 43 columns. The 71534 ordered cross pairs require no finite numerical check by the universal lemma. These counts describe the new architecture, not the exact old module count or a measured speedup. The 11,441 perfect anchor is included (q=218, d=1, N=218); every one-column minor is just a nonzero scalar. The 13,258 anchor is included as an alternative to the earlier Fourier certificate. The 9,217 and 13,781 final grid anchors are not included. The other 24 of 49 small-odd anchors are not discharged by this route.

## Formalization strategy
Use a single generic diagonal-torus lemma for all 25 profiles, with the existing generic cross lemma and independent-polynomial gluing. Prove an abstract leading-term allocation lemma via swaps; prove the actual determinant coefficient formula using the Laplace expansion or determinant multilinearity. For the concrete base certificates, use a modular elimination proof with actual row operations or a verified left-row combination, then only group-minor checks. No need to materialize the torus stack or generate the large powers. Do not activate uncompiled modules or call paper-level results kernel-certified. Strict official checker and exact full H2 endpoint are still pending.
