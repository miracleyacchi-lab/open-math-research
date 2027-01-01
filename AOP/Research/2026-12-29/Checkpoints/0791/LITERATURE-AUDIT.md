# Primary literature scope addendum: cubic and quasicubic three-factor formats

2027-01-01 04:26 UTC. This is existing literature, not a newly proved or newly Lean-verified AOP result.

Thomas Lickteig, *Typical Tensorial Rank*, Linear Algebra and its Applications 69 (1985), 95–120, DOI 10.1016/0024-3795(85)90070-9. Primary PDF: https://people.tamu.edu/~jml/lickteig.pdf.

Read §2 on printed pp. 98–99 (PDF index3–4) and separately inspected the original page images for printed p108 (PDF index13) and p110 (PDF index15). The theorem on printed p110, not p111, is confirmed.

- In §2, n,m,l are VECTOR dimensions of U,V,W. The set X_r is the affine Zariski closure of tensors of rank at most r. The author's terminology “good” means each r has affine secant dimension min(r(n+m+l−2),nml); “perfect” includes integer dimensional rank. These are not just statements of generic filling rank.
- Thm. 4.4 (printed p110) establishes good cubic shape (n,n,n), n≠3, so all secant dimensions are expected. Cor. 4.5 is the generic-rank-only consequence. The known n=3 case and, more generally, (n,n,3) odd case are separately noted in the subsequent proof.
- Prop. 4.2 (printed p108) explicitly attributes to Strassen [19, Cor. 3.10] the generic full affine tangent span for (n,n,n+2) with n≠2 mod3, r=n(n+2)/3, and (n,n,n−1) with n≡0 mod3, r=n²/3. The original image confirms the former symbol is NOT equal modulo3; OCR is ambiguous. Indeed first tangent width 3n, ambient n²(n+2), second width 3(n−1), ambient n²(n−1), so these are exact perfect full witnesses and imply all ranks by deleting/adding genuine tangent spaces. Reference [19]: V. Strassen, *Rank and optimal computation of generic tensors*, LAA 52/53 (1983), 645–685.

These results may exclude all cubic (n,n,n), n>=7, and the indicated quasicubic perfect formats (when sorted and inside the wedge) from the conservative near-balanced finite envelope. They do not close every square or near-square three-factor shape, and should not be counted as new work or new evidence of the H3 Lean theorem. No duplicate numerical tensor verification is needed for a previously proved ordinary mathematical scope.
