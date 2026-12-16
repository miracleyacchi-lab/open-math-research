import PacketBinBlocks
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Stacking all full receivers with a common constant column

If f+b ≤ m, reserve the ordinary slot for the constant column and
exclude all b−1 derivative markers. The remaining f columns can be
chosen from the same interpolation inverse. Thus one common stacked
matrix has independent columns and annihilates *every* marker.
-/
namespace RectangularH3.Packet.Bin
open Matrix Finset

noncomputable section
variable {m b f : ℕ} {t : Fin m → ℂ} (L : Layout m b) (M : Markers t)

theorem spare (h : f+b ≤ m) :
    ∃ e : Option (Fin f) → Fin m, Function.Injective e ∧ (e none).val=0 ∧
      ∀ j, j ≠ L.ord → ∀ v, e v ≠ L.A j := by
  have hp : 0 < m := Nat.zero_lt_of_lt (L.A L.ord).isLt
  let z : Fin m := ⟨0,hp⟩
  let ban (j : Fin b) := if j=L.ord then z else L.A j
  let S := (univ.image ban)ᶜ
  have hs : Fintype.card (Fin f) ≤ Fintype.card ↥S := by
    have hc := card_image_le (s:=univ) (f:=ban)
    rw [card_univ,Fintype.card_fin] at hc
    rw [Fintype.card_coe,Fintype.card_fin,show S = _ from rfl,card_compl,Fintype.card_fin]
    omega
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le hs
  have hv (i : Fin f) (j : Fin b) : (v i).val ≠ ban j := by
    intro he
    exact mem_compl.mp (v i).property (mem_image.mpr ⟨j,mem_univ _,he.symm⟩)
  have hz (i : Fin f) : (v i).val ≠ z := by simpa [ban] using hv i L.ord
  let e : Option (Fin f) → Fin m := fun i => Option.elim i z fun u => (v u).val
  refine ⟨e,?_,rfl,?_⟩
  · intro i j he
    cases i <;> cases j
    · rfl
    · exact False.elim (hz _ he.symm)
    · exact False.elim (hz _ he)
    · exact congrArg some (v.injective (Subtype.ext he))
  intro j hj u
  cases u with
  | none =>
    have := L.first j hj; have := L.size j hj; have := L.pos j; have := L.pos L.ord
    change z ≠ L.A j
    intro he
    have : 0 = (L.A j).val := congrArg Fin.val he
    omega
  | some i =>
    change (v i).val ≠ L.A j
    simpa only [ban,if_neg hj] using hv i j

theorem full_stack (h : f+b ≤ m) :
    ∃ U : Matrix (Fin m) (Option (Fin f)) ℂ, (∀ i, U i none = 1) ∧
      Function.Injective U.mulVec ∧ ∀ j, j ≠ L.ord →
        vecMul (moments t M.weights (L.A j)) U = 0 := by
  obtain ⟨e,hi,h₀,ha⟩ := spare L h
  let U : Matrix (Fin m) (Option (Fin f)) ℂ := Matrix.of fun i u =>
    Option.elim u 1 (fun v => M.inv (e (some v)) i)
  let W := moments t M.weights
  have hw (i : Fin m) (v : Option (Fin f)) : (W * U) i v = if i=e v then 1 else 0 := by
    cases v with
    | none =>
      have hh := M.low i (e none) (by simp only [Fin.le_def,h₀,Nat.zero_le])
      change (∑ l, moments t M.weights i l * 1) = _
      simpa only [h₀,pow_zero,mul_one,eq_comm] using hh
    | some v =>
      have hh := congrFun (M.recover (e (some v))) i
      change (moments t M.weights).mulVec (M.inv (e (some v))) i = _
      simpa only [Pi.single_apply] using hh
  refine ⟨U,fun _ => rfl,?_,?_⟩
  · have he (u : Option (Fin f) → ℂ) (v : Option (Fin f)) :
        (W * U).mulVec u (e v) = u v := by
      simp [Matrix.mulVec_apply_eq_sum,hw,hi.eq_iff]
    intro u w hu
    funext v
    rw [← he u v,← he w v,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hu]
  intro j hj
  funext v
  exact (hw (L.A j) v).trans (if_neg (ha _ hj _).symm)

end
#print axioms full_stack
end RectangularH3.Packet.Bin
