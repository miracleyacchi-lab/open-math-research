# Primary literature addendum — cubic and perfect quasi-cubic formats

2027-01-01 JST. Previously published results, NOT a new mathematical proof, new finite witness family, or Lean acceptance. This implements a scope correction to the conservative explicit near-balanced finite envelope. The envelope's arithmetic proof and hash are unchanged.

## 1. Direct primary source: all cubic ranks, not just generic rank

Thomas Lickteig, *Typical Tensorial Rank*, Linear Algebra and its Applications 69 (1985), 95–120, DOI https://doi.org/10.1016/0024-3795(85)90070-9. Author paper copy directly read: https://people.tamu.edu/~jml/lickteig.pdf .

The vector dimensions are n,m,l, not projective dimensions (printed p98 §2). The affine varieties X_r of border rank at most r are used (printed pp96,98). Printed p99, definition and (2.1): a format is called good if for every rank r its affine secant dimension is the expected min(r(n+m+l−2),nml). The equivalent critical-rank condition is lower independence at the floor and ambient saturation at the ceiling. Printed p110 (PDF page index15), Theorem 4.4 proves the cubic format (n,n,n) good for n≠3; Corollary 4.5 separately gives generic rank. The all-rank statement is also explicitly explained in the paper's introduction, printed p97. These pages were read directly (not inferred merely from the generic-rank corollary). For this research use characteristic zero, where tangent rank and generic image dimension agree, as acknowledged in Lickteig's §2.5 remark.

Consequently every vector cubic (a,a,a), a≥4, has expected ALL secant dimensions, including both critical signs. The sole cubic exception n=3 is outside the present 7≤a≤160 range. Theorem 4.4 does not itself classify the exceptional (3,3,3) ranks; existing prior Strassen/min3 sources supply those separately. No reinterpretation of n as projective dimension.

## 2. Exact perfect quasi-cubes (Strassen's prior primary result)

Lickteig printed p108 Proposition 4.2 attributes these precise perfect-format results to V. Strassen, *Rank and optimal computation of generic tensors*, Linear Algebra and its Applications 52–53 (1983), 645–685, Corollary 3.10, DOI https://doi.org/10.1016/0024-3795(83)80041-X . Publisher entry: https://www.sciencedirect.com/science/article/pii/002437958380041X . The mathematical conditions were verified on the original Lickteig PDF's page image because the OCR misrenders ≠.

The first family is vector (n,n,n+2) with n NOT congruent to 2 modulo 3, at r=n(n+2)/3. Indeed n+n+(n+2)−2=3n, and the displayed integer is abc/(a+b+c−2). The second is vector (n,n,n−1) with n≡0 mod3 at r=n²/3, likewise exactly the dimension quotient. Lickteig states actual tangent span of the full ambient space at these ranks. Perfection means rank count equals ambient divided by one tangent dimension, so the spanning tuple is also independent, and by deleting or adding marks all other ranks have expected dimensions. We use this precise quoted theorem, not a claim that all quasi-cubic formats are perfect. Strassen's bibliographic link is direct; the exact statement here was read from Lickteig's Proposition 4.2, not asserted to be a fresh re-read of Strassen's proof.

Sorted vector forms in the current near-balanced region 7≤a≤160 are precisely:
* (a,a,a), all a in that interval;
* (n,n,n+2), 7≤n≤160, n≡0,1 mod3;
* (n−1,n,n), 8≤n≤161, n≡0 mod3.
All are inside a≤b≤c<2b. These three disjoint families are established literature (some may already be contained in other accepted gates). No increment to newly solved proof counts.

## 3. Comparison with the actual saved prior scope

Remote pinned version: research/aop-global-20261229, 4eea452d770d5cd52fc29847ee5d939fe6123307 (CP0750). Directly read at this commit:
* AOP/Research/2026-12-29/README.md and RESIDUALS.md (both live compacted blob 3bafb8d58696e70bd8845bc88fcf1a5ff1e41d6a). They explicitly preserve earlier immutable archives and are NOT the complete chronological history. No explicit Lickteig/cubic all-rank/quasi-cubic exclusion appears in this compacted text.
* AOP/Research/2026-12-29/LITERATURE-AUDIT.md (blob 288b5a64052080c35aded8b84ddbfb635933882b) and LITERATURE-AUDIT-EXTENDED.md (blob 0b2cac4439550b4acd4829b7281146474f795bb6). Their Strassen passages address the min3 odd-square defective family; the explicit Lickteig good-format theorem and quasi-cubic perfect families were not found in the readback of these two literature notes.
* AOP-2-MinimumThree-PrimaryLiterature-ExactScope-And-FriedlandFloorCorrection-20261230.md (blob a04d500828d40048956d79027179b79b4b37dd81), §3/4, notes in connection with Bruzda–Friedland–Życzkowski that known GENERIC square/cubic ranks include (n,n,n). This is evidence the cubic generic-rank result was already known to the research, not evidence of a stored Lickteig all-rank proof certificate. Its Strassen passage discusses original mixed tangent and perfect format results, but does not explicitly give the two precise quasi-cubic exclusions above.
* AOP-ThreeFactor-Min4To160-Scope-ProvenDispatch-AndActualResiduals.md and AOP-ThreeFactor-FixedMin7To160-AllAspect-EventualClassification-FiniteResidual-Synthesis.md (CP0586, latter blob 41e7a1851d9b03364137c3b625a583d71dac9850). Their finite-remainder description is a conservative containing domain, not an assertion that EVERY below-threshold format is unknown. Neither source as read explicitly removes the three families in §2. Some perfect strict cases were already covered by the inherited V24 full ceiling and dimension equality, so the perfect quasi-cubic citation can duplicate that coverage but provides independent classical provenance.

Therefore refine the near-balanced effective-envelope residual definition by subtracting these known literature families alongside all other accepted exact gates. We checked the listed prior custody and scope sources, not every file in the repository or every old archived chat. Do not assert prior ignorance or claim these are new proofs. The threshold envelope remains an upper bound for the other potentially remaining formats, not a count of them.

The primary original paper distinguishes dimension of an affine cone from its projectivization; when reporting projective secant dimension subtract one. An independent primary-source audit has confirmed the precise vector-dimension and all-rank statements of §2, Theorem 4.4 and Proposition 4.2 by direct PDF text/page-image checks. No Lean object, independent kernel run, or official H3 certification is implied by this literature addendum.
