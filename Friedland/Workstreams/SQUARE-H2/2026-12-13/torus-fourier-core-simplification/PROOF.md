# One local matrix, fourteen small Fourier blocks, one cross witness: (13,258,258)

## Scope and status

Mathematical simplification of a complete retained square H2 anchor, not the whole H2. This uses a new specialization for the *covered-region* rank only, retaining the original 377 base coefficients and the four fixed coordinate marks, and uses independent generic pure factors for the simultaneous cross conditions. No claim that the previous fixed data, or the new Fourier data alone, satisfies every cross condition. All ranks below were independently calculated exactly in JS using modular row elimination over F_1009. verify.py independently reproduces the required arithmetic; it is supplied but not executed in Python in this session. Lean not compiled, official checker not run, no official submission.

Pinned source b0046fc8a03520d23a55e4d514905fdbb7be6976:
ResearchVerification/Friedland/SquareH2/TorusAnchor13_258Input.lean, blob c224ec398ed63472daa52043a634dd6854a70cf3.
The literal local equations are HeadCoreFactorPort.localEq/localAt and the covered/cross restriction theorem is HeadCoreSupport.conormal_zero. Prior cross reduction: 83b6dbc534e33f7f97c6198d86b00a8f7f3e54b3.

## 1. Independent covered and cross open conditions

Let A have dimension 13; both long spaces have a common six-coordinate core plus 126 disjoint two-coordinate head blocks. Each block owns 13 pure points, with both long factors supported on its head plus core. Keep four marks (e_t,e_t,e_t), t=0,1,2,3, on the common core (the first coordinate e_t is in A). Thus r=13*126+4=1642, exactly ceil(13*258^2/(13+2*258-2)).

Use the affine parameter space P of all 126 independent pure block tuples; the marks remain fixed. The joint covered-region system consists of the core equations from the marks, and each block's actual local equations from its pure points and the mark arms along that block. Its variables are the common core entries plus separate border entries. Full column rank is a Zariski open condition (choose one nonzero maximal minor at a witness). Cross conditions for b!=c use only the corresponding two pure tuples and have 52 rows/columns. It suffices to exhibit a single pair of pure tuples with nonzero cross determinant; for every ordered pair of distinct block labels the same determinant polynomial is nonzero by relabeling the independent coordinates of P. These witnesses need not agree with the covered-region witness. Over C the finite product of the covered-region minor and all pair determinants is nonzero. Thus there is a single tuple satisfying all conditions, without checking every pair at a fixed torus specialization. The restriction identities in HeadCoreSupport then imply trivial full conormal.

## 2. Base local matrix and torus covariance

Use the stored 13 pure points in dimension 13 x 8 x 8 at b=0, and the four marks. The local matrix L=[B|C] has 393 rows (13*(13+8+8)+4*4), 364 border columns (13*(8*8-6*6)), and 468 common core columns. Fix the lexicographic (i,j,k) order within border and core and use the literal derivative rows (x,y,z per pure point; head y,z per mark). These orders differ only by permutations from the Lean codes.

Exact modular elimination over F_1009 gives rank B=364 and rank L=367. In particular, three residual rows S of length 468 are obtained by row elimination with all border entries zero. The computation never presumes generic rank. For formalization it suffices to prove one nonzero 364-minor of B and three valid left-row combinations producing [0|S]; the upper rank bound is unnecessary.

Let lambda be nonzero. Scale first coordinates by lambda^A_i, common-core y coordinates by lambda^Y_j, common-core z by lambda^Z_k, leaving head coordinates unchanged. With the following weights:
A=(495,274,695,154,351,992,928,667,262,405,672,571,158)
Y=(809,325,910,764,334,281)
Z=(433,919,285,143,49,1005).

The pure tangent spaces transform by the diagonal tensor product, since varying any arm commutes with an invertible change of coordinates. The fixed coordinate marks are eigenvectors and their head-arm row spans are invariant under these diagonal transformations. More explicitly, every local derivative row after the factor scaling equals the original row times the column scale lambda^(A_i+Y_j+Z_k) divided by the scale of its varied coordinate (and for a fixed mark row its nonzero coordinate entry is simply unchanged). Consequently L(lambda)=R(lambda) L(1) D(lambda), with R and D diagonal invertible; R entries for the coordinate mark rows are the inverse of the sole nonzero column scale. Here the head weights are zero. Therefore every local border matrix has full column rank and the three residual row constraints on the common core are S D_core(lambda).

The fixed coordinate marks force all core entries with at least two coordinates equal to t, for any t=0,1,2,3, to vanish. These four sets are disjoint (their centers differ in all three coordinates). Each has 13+6+6-2=23 entries; the remaining core has 468-92=376 entries.

## 3. Fourier decomposition of the exact covered system

Work over F_1009. The element 11 has order 1008 (verified by exact powers). Set g=11^72, order 14. Choose the 126 block parameters lambda_(b,j)=11^b*g^j for b=0..8 and j=0..13. All are nonzero; their distinctness is not needed here (and follows from 0<=b<9<72). Write w=A_i+Y_u+Z_v for each surviving core coordinate. For every b, j and each of the three rows s of S, the residual equation is
sum_w s_w * 11^(b*w) * g^(j*w) * f_w = 0.
Here the sum is over coordinates, not distinct weights.

Multiply by g^(-j*r) and sum over j. The identity sum_(j=0)^13 g^(j*(w-r)) = 14 if w=r mod 14, zero otherwise, follows from the geometric sum; 14 is invertible. Thus each residue class r has the independent 27-by-n_r matrix with entries s_w * 11^(b*w). The counts for residues 0..13 are [27,27,26,27,27,27,27,27,27,27,27,27,27,26]. Each of the fourteen matrices has full column rank by independent exact elimination, so all 376 core unknowns vanish. The other 92 were already zero. Full border rank then forces all 126 border vectors zero. This proves the exact covered-region rank condition over F_1009. Lift the chosen modular factors to integers; a nonzero maximal minor modulo 1009 is nonzero over C. No need to form the huge covered matrix explicitly.

## 4. One cross matrix

Use two independent blocks with original unscaled pure factors and the original first-axis scaling by 11^(36*i), with both two-coordinate head factors unchanged. Rows (t,arm,j), columns (i,u,v); arm 0 entries [j=v] X_ti Y_tu, arm 1 entries [j=u] X_ti Z_tv 11^(36*i). The one 52-by-52 matrix has rank 52 over F_1009. By Section 1 this proves every required cross polynomial nonzero, without a cyclic-period covering of pair differences. In particular the new covered witness is not required to satisfy the cross determinant tests simultaneously modulo a finite field.

## 5. Conclusion and remaining verification

The common parameter-space argument gives full original tangent span at the exact r=1642 over C. The standard existing bounded-grid minor argument gives BoundedSquare 13 258, retaining the original integer factor bound and quantifier order. This is a finite-anchor mathematical proof using one base local elimination (393x832), fourteen matrices no larger than 27x27, and one 52x52 cross witness. Previously there were 126 local tests, one 468-column stack, and 15750 ordered cross tests (35 after the previous periodic reduction). The new route eliminates repeated large local eliminations, the large stack, and pair enumeration. No measured Lean runtime reduction claimed.

For Lean, prefer a generic covered-rank lemma accepting border injectivity and actual residual left-row combinations, the elementary character-sum projector, and a common parameter-space nonzero-minor gluing lemma for the independent pure blocks with fixed coordinate marks. Do not use the old boolean localOK/stackOK/crossOK theorem as an endpoint requiring the former fixed input; reuse the lower-level HeadCoreSupport.spans and exact bounded-grid bridge instead. Verify certificates and each new interface under the official three-axiom rules. No additional assumptions in the mathematical anchor; Lean and the official H2 submission remain incomplete.
