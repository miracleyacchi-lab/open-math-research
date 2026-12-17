# FORTYEIGHT §2: one conormal, genuine relations, and the restricted Hessian

This addendum concerns the containment implication in **LIFTS**, lines 7–22, used by **FORTYEIGHT** §2. The exact manuscript hashes are in the sibling mixed-contact audit's PAPER_INPUTS.sha256. The previous audit did not count the extension of the conormal as Lean. The following results supersede that *local* status. All names are under RectangularH3.FortyEight.Mixed.

## M / Lean: precise content

1. **invariant_conormal, triple_conormal.** Let J be the literal addition Jacobian in the three affine marked factors. At a mark z of maximum Jacobian rank with linearly independent pair radials, choose any nonzero T with J(z)ᵀT = 0. There is a polynomial W in the original marks, invariant under all label permutations, with W(z)=T and **polynomial identity** JᵀW=0. For every finite list of polynomials in (marks, conormal) nonvanishing at (z,T), W is nonzero and all those tests are nonzero on a common principal open after substitution. The open may depend on the list. This does **not** mean the graph dominates the entire incidence variety.

   The proof extends T by section_at_max28, uses kernel_identity28, then interpolates on the free orbit using orbit_delta28. Relabeling acts on equations of the transposed system and not on coordinates of T; this is different from equivariance of a velocity. Linear independence of the pair radials implies freeness, and rank_transpose discharges the transposed maximal-rank condition. The tests are pulled back by evaluate_graph28. Maximal ranks on the incidence stratum still need to be attained at the chosen pair if those ranks are intended to be preserved.

2. **true_jet.** At the same maximum-rank condition, *any* T in the transposed kernel and *any* actual relation u in ker J satisfy Tᵀ(∂ᵢJ)u=0 for every marked coordinate i. This follows by jet_range28 because (∂ᵢJ)u lies in im J. There is no derivative of W in this contraction: the value T is held fixed. This is a bilinear pairing, not a Hermitian one.

3. **contracted_entry, local_jet, true_radical.** In the actual triple variables, contractedJet has zero entries between distinct labels. Its block at t, after reassociation of coordinate order, is
   `[ Hₜ  Dₜᵀ ; Dₜ  0 ]`.
   Here Hₜ pairs first and second velocities by T with the third mark fixed, and Dₜ evaluates the pair tangent against each third-coordinate contraction of T. The entries and sums are proved by formal differentiation of the displayed Jacobian, without a block-rank premise. In particular the actual pair part uₜ satisfies
   `Dₜ uₜ=0` and `ηᵀ Hₜ uₜ=0` for every η with `Dₜ η=0`.
   This holds for all a,b,c,r; it needs neither symmetry nor linear independence of the radials, only maximum Jacobian rank and the two actual kernel equations. In affine coordinates Dₜ is indexed by all c slices; restricting its codomain to the dual of their span does not change its kernel.

4. **project_radical.** The projection of the **local block** kernel onto the pair coordinates equals the radical of Hₜ on ker Dₜ, even for deficient Dₜ. The converse uses the annihilator of a kernel as the image of the dual map, via Mathlib. No equality of this radical with the projection of the **global Jacobian** kernel follows or is asserted.

## O / not supplied by these modules

The calculation is before projectivizing; the two scaling directions must still be quotiented when counting m. Identifying global S, common m,H,w, true nonstationarity (STATIONARY_FOURIER), the lift of nonzero targets in LIFTS, the contact-tensor dimension identities, and the final numerical exits are not consequences of the four statements above. These modules are not a proof of PaperInputs.largeFirst, a new closed PaperInputs field, an external kernel implementation, or an official submission.

## C / scope and replay

New modules only: Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Aggregate compiler time 12.276 s, maximum per-process RSS 2,458,224 KiB; leanchecker 7.010 s, maximum 2,134,772 KiB. Kernel replay checks named modules against built imports. All printed axioms are propext, Classical.choice and Quot.sound. The display script checks text identity against ActualJacobian28 from the source snapshot (renaming the declaration and two transparent index aliases only); it is not a substitute for Lean or for final integration.

LEAN_INPUTS.sha256 pins the 20 import-closure sources in LeanWave39/LongPencil/Sources at 53cb39adbdab13938d59043c48fdb7ce2bc1578b. MIXED_INPUTS.sha256 pins the four sibling mixed-contact modules. From this directory pass the sibling module directory as MIXED, and provide the compiler and Mathlib packages on PATH/LEAN_PATH:

```bash
set -eu
: "${MIXED:?directory containing MixedContactTriple.lean}"
BASE=$(git rev-parse --show-toplevel)
SRC="$BASE/Friedland/Workstreams/RECT-H3/2026-12-16/paper/LeanWave39/LongPencil/Sources"
HERE=$PWD
sha256sum -c SHA256SUMS
(cd "$BASE" && sha256sum -c "$HERE/LEAN_INPUTS.sha256")
(cd "$MIXED" && sha256sum -c "$HERE/MIXED_INPUTS.sha256")
python3 check_display.py "$SRC"
OUT=$(mktemp -d)
export LEAN_PATH="$OUT${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r m; do
  case "$m" in
    MixedContactConormal|MixedContactHessian|MixedContactLocal) dir="$HERE" ;;
    MixedContact*) dir="$MIXED" ;;
    *) dir="$SRC" ;;
  esac
  (cd "$dir" && lean -j1 -M3350 -DwarningAsError=true -o "$OUT/$m.olean" "$m.lean")
done < BUILD_ORDER
for m in MixedContactConormal MixedContactHessian MixedContactLocal; do leanchecker -v "$m"; done
```

During incremental work reuse only objects matching the toolchain and transitive hash closure. The fresh replay recipe includes all imports; the measurements above exclude unchanged imports and lock waits.
