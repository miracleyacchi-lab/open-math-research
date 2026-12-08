# Friedland H1 boundary recovery and complete candidate assembly

Status on 2026-12-08 JST: external exact arithmetic verified; newly generated Lean sources are NOT compiled or officially accepted. No upstream PR created. The official root reduction #169348 remains merged. The current session found no open PR among the owner's six official submissions and no title-search match for the exact H1/H2 branch; the search is not exhaustive. A read of the official root reduction at c9cf070acece7666ecfd67fc76e006d3c4d1960a returned HTTP 429, so no official-fork or upstream write was attempted.

## New compact boundary candidates

The generator builds the literal two-boundary reduction and two proof candidates. It uses packed natural-number rows and an explicit determinant lift from GF(p) to the complex field, based on the archived boundary construction. The new proof templates must be compiled; the computational cost of their new packing method is unknown.

- b10: GF(11), 308 by 329, exact right inverse. 94,864 entries of AB=I; 308 packed row equations. Factor SHA256 cb5357bf1dad3da4bc870c3555e2c5bb91cb27d1437c8795c8bfa3794f692d16; inverse SHA256 c75512c7fedf6dbb8090af5b911bb3d9973dfe389e6966b5a698f9b48123dec6.
- b28: GF(3), 812 by 829, exact new right inverse. 659,344 entries of AB=I; 812 packed row equations. Factors from the archived Tensor_7_28_border_F3_certificate.json blob 799ad756d84b1dcbd1a28088bc5bd422cc050b35; factor SHA256 a0f3634d769f3fd97a28e076a576a36414395cbe872e61168e05db276403611e; inverse SHA256 28ebb0d873d9f8e483b32d0a52eb0b1312e6fdf3da0f535529d3f044b633f8bc.
- Independently decoded all 774,480 literal derivative entries and every inverse digit. All row groups have exact coverage. New generated sources: reduction 2038 bytes (735d1cb06ef44cfd24d67fd504320b446bdecfc7fd2394b52e819044f688f34d), b10 153132 bytes (10b0207997064de125462ee3721e6e74384880b251a8502547805d67a97b7660), b28 462492 bytes (50b10a5e993de2c293e5d72e75d8d94e0bd578a1875214dc49853b4ecc02fdb0). No official lint or Lean verification claimed. These are not the historical three sources.

## Rebuild and verify outside Git

The generator has the boundary Lean template and the compact archived GF(3) factors embedded. Run with Python and NumPy 2.3.5:
```
python3 prepare_boundary.py --assemble --repo /path/to/open-math-research --out /tmp/friedland-candidates
```
It invokes the earlier compact numerical, s28, and b85 generators, checks the exact historical 96-path set and seven original hashes, assembles ZIPs outside Git, and marks every official check pending. The b85 repair remains a NEW uncompiled variant, not the historical verified exact source. Local generation and dependency audit passed for 88 new files; full assembly was not executed in the chat container (old seven and b85 wrapper unavailable there). The workflow artifact route, if available, avoids the old huge fork. It never opens a PR.

For standalone diagnostics only (literal target definitions, not actual official ancestor imports):
```
python3 prepare_boundary.py --verify-diagnostics --repo /path/to/open-math-research --out /tmp/friedland-candidates/diagnostics
```
The default explicitly assumes numerical row-check equations and checks their algebraic consequences. The optional --full additionally attempts full standalone numeric checks under limits. Neither replaces the official checker. The diagnostic runner has not yet been exercised in a Lean environment.

User-facing local boundary ZIP is 719020 bytes, SHA256 2ac23ef9ee2307394d6e4877f1e13fffb2856c7aedb8b82eb1f05bc86c00c168. Generator SHA256 a30d93fcfd02d006f2b6c9c2399210239efe0e08694debbfd7735d875b6a676a. Do not commit generated Lean dumps or ZIPs, caches, or logs to the research repository. No changes to existing Lean verifier or history.
