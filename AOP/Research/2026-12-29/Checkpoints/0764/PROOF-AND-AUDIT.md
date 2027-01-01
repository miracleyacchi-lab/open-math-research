
# Exact genuine two-receiver/mixed donor path certificate for k=3

Status: one exact finite witness and a mathematical dimension argument, not Lean. This certificate extends the previous m=6 (k=2) example to k=3 and includes multiple physically shared receivers. It is not a proof for arbitrary k or a claim of previously unknown classification.

## 1. Fixed input and arithmetic

Use t=3k=9, a=t-1=8, b=2t+1=19. The four vector-space dimensions are (8,8,19,19), ordered as (19,8,8,19) in this calculation. Ambient affine dimension N=23104, affine tangent dimension T=51, r=floor(N/T)=453, with N-rT=1. The b-axis split 6+13 has populations 143+310 and rooms +2,-1. Write C^b for split-axis space, W=C^8 tensor C^8 tensor C^19, dim W=1216. Put h=23 ordinary marks per slot, G=32 remaining core tangent columns after radial removal, H=dim W-r=763 and q=H-hG=27. The general sure proof of arithmetic no same-sign splits and ordinary-core independence is in the previous independent audit, SHA256 of its README 33768c52a4332fd3537eb2e036a59f55ce43c4d0c4f483226c0bb079b703bb48.

The 437 ordinary marks, indices 0..436, are assigned h=23 at each of the 19 split-axis basis labels e_j. Two five-edge receiver paths have slot ranges 0..5 and 6..11, extra marks 437..441 and 442..446 respectively, labels e_j-e_{j+1} in their respective path. One six-edge donor path, slot range 12..18, extra marks 447..452, similarly labeled. All points, including extras, are at the same original independent core tuple. No replacement of one endpoint by unrelated marks occurs.

Core marks are generated in point/factor/coordinate order, LCG GF1009 seed42. Each factor has first coordinate1 and remaining coordinates 1+state%1008, with uint32 state := 1664525*state+1013904223 modulo 2^32. The labels and all components are included literally in replay.json. Core coordinate row order is lexicographic with the final coordinate fastest. Each remaining tangent column replaces a core component by unit e_j, j starting at1, for core axes 0,1,2 in order. Split-axis replacement columns and radial equal the full split-axis space tensored with that pure core vector; e_j labels are integer vectors and negative coordinates are legitimate.

## 2. Exact implementation and reproducibility

Compile and run:

    g++ -O3 -std=c++17 -Wall -Wextra -pedantic replay.cpp -o replay
    ./replay > new.json
    cmp new.json replay.json
    sha256sum -c SHA256SUMS

The recorded actual compile used the optional -march=native flag. All field arithmetic is exact unsigned integer arithmetic with modular reduction. Each accumulation uses at most 1216 terms, each <=1008^2, so the uint32 sums do not overflow. The LCG deliberately uses uint32 modulo 2^32. The prime is 1009. The column basis is maintained with one normalized first-nonzero pivot per independent column, and stores original pivot row and source index and product of nonzero pivots. For tracked small path matrices, simultaneous operations on source-coordinate identity columns give the exact kernel relations. The source verifies every such relation against every original path row.

The quotient table computes the projection of each standard basis vector modulo the pivot-column span: if p is a pivot and its normalized echelon column is e_p+sum_{i>p} a_i e_i, then [e_p]=-sum_{i>p} a_i [e_i]. Free rows give unit vectors; descending pivot order computes all images. This explicitly gives the linear quotient map, not a random projection. The replay checks the S table annihilates all actual input pure core vectors and each ordinary group quotient table annihilates every basis column. The projected tangent source vectors and receiver/donor coupling columns use these tables. All previously accepted k=2 certificates were left untouched.

## 3. Real finite-field ranks and receiver coupling

The 453 pure core marks span S of rank453. The quotient W/S has dimension763. Each of the 19 ordinary groups of 23 core tangents has exact rank736=hG, so the slot quotient is 27-dimensional. All 16 extra tangent spaces have rank32 in W/S, and all 32 incident endpoint projections have rank27.

* Receiver 0..5: 162 rows by160 columns, rank160, coker2.
* Receiver 6..11: 162 rows by160 columns, rank160, coker2.
* Donor 12..18: 189 rows by192 columns, rank189, kernel3.
* Thus the two five-edge final transfer ranks are (160-5*27)=25; the six-edge final transfer rank is (189-6*27)=27.
* Each of the three independent donor-kernel vectors is recorded in their full 192 physical edge-coordinate arrays. Every single donor edge receives a faithful 3-dimensional kernel projection, checked independently for all six edges.

At a single donor mark, initially e_j-e_{j+1}, move its label by +e5+e11. Again the same core tangent vector with the same coefficient enters both receivers. There is no independent choice of the two rows of one receiver and no separate donor realization. The displacement gives a 4-by-3 map from the donor kernel to the direct sum of the two actual receiver cokernels.

For site447, its columns in the fixed free-row quotient/kernel bases are

    [ 73, 487, 726, 721]
    [171, 129, 369,  42]
    [915, 430,  95, 937].

The upper three rows have determinant 113518005 (mod1009 = 460), giving rank3. Thus the actual receiver stack consumes the entire donor kernel. This construction also gives rank3 at every other one of the six donor sites (each checked separately and recorded); one site is sufficient. The program separately constructs the actual 513-by-512 joined moved matrix for site447 with +e5+e11, and obtains rank512, rather than inferring this from count or isolated map rank. Its normalized elimination product is604 modulo1009 and free row list [512].

## 4. Characteristic-zero correctness and all ranks for this exact tuple

The full tangent-space sum contains C^19 tensor S, rank19*453=8607 in the modular matrix. Taking the exact quotient, the sum of ordinary core columns is direct across all 19 slots and rank19*736=13984. Taking its quotient gives exactly the three path matrices above.

Before the move, the actual GF1009 rank is 8607+13984+160+160+189=23100. The three disjoint split-axis path groups give the same characteristic-zero upper bound by their source and ambient dimensions (the seven-slot donor group loses at least three columns). After the one physical move, the actual GF1009 rank is 8607+13984+512=23103 = rT. All entries in the unquotiented tensor tangent matrix at these marks are integers; a nonzero modular rank-rT minor has a nonzero integer determinant, so the stated rank holds over characteristic zero as well. This proves the expected secant dimension in the floor-critical rank453 by Terracini. The corresponding lower ranks follow by taking subsets of the independent affine tangent spaces.

Because the ambient affine dimension exceeds this rank by exactly one, a basis pure tensor outside the 453-point tangent span exists (pure tensors span the ambient space, otherwise their span would be contained in this proper hyperplane). Adding the point represented by that tensor supplies that pure tensor via its own radial tangent column, and fills the ambient at rank454. All larger ranks remain full. Thus every rank is mathematically nondefective for this exact shape. The same argument applies to the earlier k=2 witness (5,5,13,13), r128, rank4224 in ambient4225; rank129 and above follow without another costly raw-matrix run. The previous audit's statement that ceil was not explicitly computed is therefore not an unresolved mathematical obligation for k=2.

## 5. Generalization boundaries

For general k>=2, the preceding ordinary-core construction supplies the h ordinary tangent ranks and individual endpoint surjectivity. It does not imply five-/six-edge joint transfer ranks. In the independent audit counterexample, alpha_i(x,z)=x, beta_i(x,z)=x+Jz with common injective J gives full endpoints and even jointly injective pairs, but terminal transfer rank s=2k-1 instead of the required q or 5s. Thus a proof must exploit the actual geometric couplings induced by shared core marks.

Under the required path conditions, k-1 receivers each have cokernel2, one six-edge donor has kernel2k-3. The finite k=3 certificate exhibits that the genuine one-mark simultaneous stack can have full rank even when two receivers are active and rows are tied through same core tangent. However, fixed donor endpoint evaluation across the growing family of receivers is not yet proved generically for arbitrary k. It would suffice to find a faithful projected donor kernel in one edge tangent and a collection of receiver cokernel functionals whose restrictions jointly span its dual; proving those restrictions independently arbitrary is not justified by the ordinary-core rank argument or by any finite number of tested seeds. No conclusion for k>=4 is claimed here.

