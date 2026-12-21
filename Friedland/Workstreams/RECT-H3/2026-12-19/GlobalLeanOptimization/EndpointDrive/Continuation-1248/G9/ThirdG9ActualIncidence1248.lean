import ThirdG9G2RadicalRanks1226
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace RectangularH3.ThirdG9
open scoped BigOperators

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]
variable {I B : Type*}

/-- Read the original roster through its donor partition; this can only
relabel the original physical positions, not duplicate or resample a mark. -/
def actualDonorBlock (part : I → B) (p : I → X × Y) (b : B) :
    {i // part i = b} → X × Y := fun i => p i

def assembleActualRoster (part : I → B)
    (p : ∀ b : B, {i // part i = b} → X × Y) : I → X × Y :=
  fun i => p (part i) ⟨i,rfl⟩

omit [AddCommGroup X] [AddCommGroup Y] in
theorem actualDonorBlock_assemble (part : I → B)
    (p : ∀ b : B, {i // part i = b} → X × Y)
    (b : B) (i : {i // part i = b}) :
    actualDonorBlock part (assembleActualRoster part p) b i = p b i := by
  rcases i with ⟨i,hi⟩
  subst b
  rfl

/-- Each edge's two coordinates are read at the original labels. An edge has
one donor block by construction: both ends lie in that block's fibre. -/
def actualBlockIncidence (part : I → B) (b : B)
    (E : {i // part i = b} → {i // part i = b} → Prop)
    (F : X →ₗ[K] Y →ₗ[K] K) (q : {i // part i = b} → X × Y) : Prop :=
  (∀ i, F (q i).1 (q i).2 = 0) ∧
  ∀ i j, E i j → F (q i).1 (q j).2 = 0

/-- Exact product of fixed-form zero loci on the original labelled roster.
The converse witness uses each original coordinate exactly once. This is a
set-level statement; no algebraic dimension claim is implicit in it. -/
def actual_incidence_product
    (part : I → B)
    (E : ∀ b : B, {i // part i = b} → {i // part i = b} → Prop)
    (F : X →ₗ[K] Y →ₗ[K] K) :
    {p : I → X × Y // ∀ b, actualBlockIncidence part b (E b) F
      (actualDonorBlock part p b)} ≃
    (∀ b, {q : {i // part i = b} → X × Y // actualBlockIncidence part b (E b) F q}) where
  toFun p b := ⟨actualDonorBlock part p.val b, p.property b⟩
  invFun q := ⟨assembleActualRoster part (fun b => (q b).val), fun b => by
    have he : actualDonorBlock part (assembleActualRoster part (fun b => (q b).val)) b =
        (q b).val := funext (actualDonorBlock_assemble part (fun b => (q b).val) b)
    rw [he]
    exact (q b).property⟩
  left_inv p := Subtype.ext (funext fun _ => rfl)
  right_inv q := funext fun b => Subtype.ext
    (funext (actualDonorBlock_assemble part (fun c => (q c).val) b))

/-- Step C's exact sign after the actual G8 donor costs have been supplied.
The bridge penalty is counted once, rather than charged in every donor. -/
theorem actual_projection_budget_neg
    [Fintype B] (loss allowance : B → ℚ) (gap bridge : ℚ)
    (hblock : ∀ b, loss b ≤ allowance b)
    (hmargin : (∑ b, allowance b) + bridge ≤ gap) :
    -gap - 1 + (∑ b, loss b) + bridge < 0 := by
  have hs : (∑ b, loss b) ≤ ∑ b, allowance b :=
    Finset.sum_le_sum fun b _ => hblock b
  linarith

#print axioms actualDonorBlock_assemble
#print axioms actual_incidence_product
#print axioms actual_projection_budget_neg
end RectangularH3.ThirdG9
