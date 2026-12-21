import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-! The last w actual coordinates of the V24 segment. A tail
variable has w slots and cannot silently move support. -/
namespace RectangularH3.X2

def segmentTailEmbed0245 {K : Type*} [Field K] {v w : ℕ} (hw : w ≤ v) :
    (Fin w → K) →ₗ[K] (Fin v → K) where
  toFun y i := if h : v-w ≤ i.val then y ⟨i.val-(v-w),by omega⟩ else 0
  map_add' y z := by
    funext i
    change (if h : v-w ≤ i.val then (y+z) ⟨i.val-(v-w),by omega⟩ else 0) = _
    by_cases h : v-w ≤ i.val
    · simp only [dif_pos h, Pi.add_apply]
    · simp only [Pi.add_apply, dif_neg h, add_zero]
  map_smul' c y := by
    funext i
    change (if h : v-w ≤ i.val then (c • y) ⟨i.val-(v-w),by omega⟩ else 0) = _
    by_cases h : v-w ≤ i.val
    · simp only [dif_pos h, Pi.smul_apply, RingHom.id_apply]
    · simp only [dif_neg h, Pi.smul_apply, smul_zero]

theorem segment_tail_embed_at_0245 {K : Type*} [Field K] {v w : ℕ} (hw : w ≤ v)
    (x : Fin w → K) (i : Fin w) :
    segmentTailEmbed0245 hw x ⟨v-w+i.val,by omega⟩ = x i := by
  dsimp [segmentTailEmbed0245]
  have h : v-w ≤ v-w+i.val := by omega
  rw [dif_pos h]
  apply congrArg x
  apply Fin.ext
  change v-w+i.val-(v-w)=i.val
  omega

theorem segment_tail_embed_injective_0245 {K : Type*} [Field K] {v w : ℕ} (hw : w ≤ v) :
    Function.Injective (segmentTailEmbed0245 (K:=K) hw) := by
  intro x y h
  funext i
  have hs := congrFun h (⟨v-w+i.val,by omega⟩ : Fin v)
  simpa only [segment_tail_embed_at_0245] using hs

theorem segment_tail_embed_mem_0245 {K : Type*} [Field K] {v w : ℕ} (hw : w ≤ v)
    (x : Fin v → K) :
    x ∈ (segmentTailEmbed0245 (K:=K) hw).range ↔
      ∀ i : Fin v, i.val < v-w → x i = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ i hi
    have h : ¬ v-w ≤ i.val := Nat.not_le.mpr hi
    change (if d : v-w ≤ i.val then y ⟨i.val-(v-w),by omega⟩ else 0) = 0
    rw [dif_neg h]
  · intro h
    let y : Fin w → K := fun i => x ⟨v-w+i.val,by omega⟩
    refine ⟨y,?_⟩
    funext i
    by_cases hle : v-w ≤ i.val
    · change (if d : v-w ≤ i.val then y ⟨i.val-(v-w),by omega⟩ else 0) = x i
      rw [dif_pos hle]
      apply congrArg x
      apply Fin.ext
      change v-w+(i.val-(v-w))=i.val
      omega
    · change (if d : v-w ≤ i.val then y ⟨i.val-(v-w),by omega⟩ else 0) = x i
      rw [dif_neg hle,h i (Nat.lt_of_not_le hle)]

theorem segment_tail_embed_finrank_0245 {K : Type*} [Field K] {v w : ℕ} (hw : w ≤ v) :
    Module.finrank K (segmentTailEmbed0245 (K:=K) hw).range = w := by
  have h := (LinearEquiv.ofInjective (segmentTailEmbed0245 (K:=K) hw) (segment_tail_embed_injective_0245 hw)).finrank_eq
  rw [← h]
  simp

#print axioms segment_tail_embed_mem_0245
#print axioms segment_tail_embed_finrank_0245
end RectangularH3.X2
