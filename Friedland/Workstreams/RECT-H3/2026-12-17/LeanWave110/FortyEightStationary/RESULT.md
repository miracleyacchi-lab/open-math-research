# FORTYEIGHT §2: the stationary-to-nonstationary connection

One new module, no changes to verified sources. The paper dependency is
58927f72:FORTYEIGHT.md §2 → e4a9da05:OLD_CODE_GROWTH.md §1
→ d6821a71:STATIONARY_FOURIER.md. Exact paper paths and hashes are included.
In the displayed Lean theorems `rawJac` has the literal coefficients of
`jac28`, as verified in the frozen conormal packet.

## M / Lean

At one fixed genuine tuple of triple marks, let R be the span of all
actual pair radials and Q the quotient pair space by R. For each label t,
`secondArm z t` is the image of the actual linear map B → Q taking
v to [x_t ⊗ v]. The map `codedSecond z` takes the tuple of classes in
these spaces (their finite direct sum) into c copies of **the same Q**,
taking the weighted sum with weights from exactly the marked third-axis
coordinates. This is the coordinate form of the coded direct sum into
Q ⊗ C, not a different ambient space for each arm.

- `jac_slice` proves the explicit evaluated Jacobian identity, one
  actual third index at a time. Each summand consists of the derivative
  of the pair times the third coordinate plus the radial times the
  third velocity.
- `stationary_of_codedSecond`: If `codedSecond z` is injective, and
  u belongs to the actual Jacobian kernel with every first velocity in
  its own first marked line, **all pair components of u vanish modulo R**.
  Project each third slice, using that the first summands are then
  radial and the third-velocity summands always are. The resulting exact
  coded pure-second equation gives each pure-second class zero by
  injectivity. This does not claim the affine relation u itself is zero.
- `first_witness_of_codedSecond`: Under the same injectivity hypothesis,
  an actual relation with one nonzero pair component modulo R admits
  a first-nonstationary component at some label **of that same
  relation**. Neither the label nor its component is prescribed.

All three hold for any natural dimensions and fixed placement; no
rank genericity or Hessian assumption is used in this connection.
`FullActive28.full_active28` supplies the nonzero *pair* witness
under defect on its generic open. The above connection supplies the
first-projective witness on the intersection with the coded injectivity
open. `OrbitKernel31.orbit_kernel31` and `MixedContactTriple.triple_select`
work downstream of that point, subject to their own conditions.

## O

No generic injectivity of `codedSecond` is established here. The true
coded pure-second-arm witnesses, cyclic propagation and capacity
argument of STATIONARY_FOURIER are still needed to discharge this
hypothesis. The result does not close a PaperInputs field or prove H3.

## C

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The new module compiled with warnings as errors in 3.595s, 2,447,084 KiB
peak process RSS. Leanchecker -v replay took 2.602s, 2,128,400 KiB.
The theorem axioms are propext, Classical.choice and Quot.sound only.
These are new-module checks against the unchanged built import
environment, not an external implementation, final whole-closure
replay or an official checker invocation.
