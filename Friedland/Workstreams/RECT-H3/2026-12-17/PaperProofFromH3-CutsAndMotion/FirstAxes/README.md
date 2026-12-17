# G49A §1.2 actual weighted cycle factors

These modules extend the checked actual matrix and polynomial-image proof.
They do not change/recheck earlier code.

- `SixOneCycleDet134` proves the exact one-orbit weighted determinant:
  the only permutations with potentially nonzero Leibniz terms are the
  identity and that same cycle. Includes the diagonal/fixed-point formula.
- `SixOneCycleNull134` constructs from determinant zero a left-null
  vector with no zero coordinate on the affected orbit. In consecutive
  cycle coordinates this exactly characterizes the image by one equation.
- `SixOneRootRadii134` gives exact simple and disjoint nonzero root sets:
  normalized factors with distinct positive radii are pairwise coprime,
  and a root is a root of exactly one factor.
- `SixOneCycleWeights134` realizes a prescribed radius by changing one
  actual edge weight per nontrivial cycle.
- `SixOneDisjointCycles134` identifies the concrete disjoint-cycle
  operator with the block diagonal one and proves its determinant product.
- `SixOneShiftCycles134` identifies actual shifts on the two permissible
  odd-receiver widths with the corresponding equal-length consecutive
  cycles. These are small label identity checks, not width/rank scans.

The hashed manifest differentiates the checked modules from any unverified
draft. No claim of actual bin rank, split-tail kernel bound, simultaneous
raw marks, or a final SIX_ONE/H3 proof. The existing paper uses the
split-bin support induction after these determinant and root components.
