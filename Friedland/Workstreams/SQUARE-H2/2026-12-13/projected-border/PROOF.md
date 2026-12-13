# Eliminating the private border of each projected bilinear form

This follows §2 of [the existing adapted-factor construction](../adapted-factor-border/PROOF.md). The preceding [projection](../projected-head/ProjectedHead.lean) is verified in run 49095306562. The new step removes the local bilinear forms from the universal kernel test.

For a given head let v be the shared core and x the concatenation of all private borders. In each first-axis slice the private entries are the corner, h remaining entries of the first row and h remaining entries of the first column. Thus each slice needs 2h+1 coordinates. The core entries are the original first-matrix transform of v. The projected pure rows and the mixed rows are exactly

    A x = -u(v),    B x = -w(v).

Here A is block diagonal. The row of A at the slice's own point vanishes by the pivot projection. The mixed coefficients use the original inverse U, with no assumption that those coefficients are independent. The lemmas linear_radial and linear_mixed prove the two displayed equalities on actual conormals.

Use the two finite matrix checks PA+NF=I, T(BN)=I, with the first performed separately for every slice. N has 2h+2−a columns per slice, truncated at zero. This includes the empty second stage. Now x = NFx − Pu, so BN(Fx) = BPu − w. Hence

    x = NT(BPu − w) − Pu.

The Lean declaration forced reconstructs the unique possible local form from v by this formula. No existence assumption is needed for v. The residual test substitutes the reconstructed form into all original equations. If v is zero then the reconstructed form vanishes. The original modular lifting theorem therefore yields the bounded integer-grid witness in bounded_of_core.

The concrete pivot identities and the residual kernel test on the original literal cases still require Lean proofs. The 12 unit obligations of the restricted provider and the rest of the simplified endpoint do not follow from this reduction.

## Local evidence

The preceding 19-file projected-head body (173,178 bytes) and the new module were strictly built and replayed under Lean 4.33.1. The eight new axiom reports list only propext, Classical.choice and Quot.sound. The resulting one-file body also passed strict build, independent leanchecker and upstream restricted code lint, with 181,723 bytes and SHA-256 7ef9eae8b3e730bc45396e804fd3bfe652d215a8b3adbec74aa0df9144f76ff4.

Run `python3 scripts/friedland_compact_body.py square-border /tmp/SingleBorder.lean` from the checkout root with a fresh output path to reproduce the compact module. The output includes its original dependencies and ends at the conditional bounded witness. It does not include the full square endpoint.

The older simplified endpoint, generated with mode square-endpoint after exact-assembly/stage.py in an isolated checkout, is 1,410,230 bytes. It passed the shared --code lint after the three renamings. That mode does not test the official file size. The local safety guard stopped its monolithic build when available memory fell below 2,000,000 KiB. No build or kernel result is claimed for the full square endpoint. Use the separate compact proofs for further integration.
