import FourierMainQuarter130
import FourierRadialCount130

/-! Actual owner roots and availability of the extra radial frequencies.
The same owner placement is used in the root exclusions and in the
zero-padded geometric coefficient equations. -/
namespace RectangularH3.FortyEight.Fourier.Main
open RectangularH3.StationaryFourier129 RectangularH3.Fourier129 RectangularH3.Fourier130
noncomputable section

variable {I J : Type*}

def ownerParam131 (f : I ↪ J) (x : I → ℂ) (dummy : ℂ) (j : J) : ℂ := by
  classical
  exact if h : j ∈ Set.range f then x h.choose else dummy

theorem ownerParam_on131 (f : I ↪ J) (x : I → ℂ) (dummy : ℂ) (i : I) :
    ownerParam131 f x dummy (f i) = x i := by
  classical
  unfold ownerParam131
  have h : f i ∈ Set.range f := ⟨i,rfl⟩
  rw [dif_pos h, show h.choose = i from f.injective h.choose_spec]

theorem ownerParam_off131 (f : I ↪ J) (x : I → ℂ) (dummy : ℂ) (j : J)
    (h : j ∉ Set.range f) :
    ownerParam131 f x dummy j = dummy := by
  classical
  unfold ownerParam131
  rw [dif_neg h]

theorem ownerParam_eq_iff131 (f : I ↪ J) (x : I → ℂ) (dummy : ℂ)
    (hx : Function.Injective x) (hd : ∀ i, x i ≠ dummy) (i : I) (j : J) :
    x i = ownerParam131 f x dummy j ↔ f i = j := by
  constructor
  · intro h
    by_cases hj : j ∈ Set.range f
    · obtain ⟨k,rfl⟩ := hj
      rw [ownerParam_on131] at h
      exact congrArg f (hx h)
    · exact (hd i (h.trans (ownerParam_off131 f x dummy j hj))).elim
  · rintro rfl
    exact (ownerParam_on131 f x dummy i).symm

theorem ownerParam_property131 (f : I ↪ J) (x : I → ℂ) (dummy : ℂ)
    (P : ℂ → Prop) (hx : ∀ i, P (x i)) (hd : P dummy) (j : J) :
    P (ownerParam131 f x dummy j) := by
  by_cases h : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := h
    rw [ownerParam_on131]
    exact hx i
  · rwa [ownerParam_off131 f x dummy j h]

theorem mainBase_owner131 {p b : ℕ} (ξ : ℂ)
    (hxi : Function.Injective (fun i : Fin p => ξ^i.val)) (hx : ‖ξ‖=1)
    (f : Fin p ↪ Fin b) :
    (∀ j, ownerParam131 f (fun i => ξ^i.val) 2 j ≠ 0) ∧
    (∀ i j, ξ^i.val = ownerParam131 f (fun i => ξ^i.val) 2 j ↔ f i = j) := by
  refine ⟨?_, ownerParam_eq_iff131 f _ 2 hxi (root_not_dummy130 hx)⟩
  apply ownerParam_property131 (P := fun x => x ≠ 0)
  · intro i
    have hne : ξ ≠ 0 := by intro h; simp [h] at hx
    exact pow_ne_zero _ hne
  · norm_num

theorem mainExtra_owner131 {p b s : ℕ} (f : {i : Fin p // i ∈ marked129 p s} ↪ Fin b) :
    (∀ j, ownerParam131 f (fun i => mainExtra130 i.val) (-1) j ≠ 1) ∧
    (∀ i j, mainExtra130 i.val = ownerParam131 f (fun i => mainExtra130 i.val) (-1) j ↔
      f i = j) := by
  constructor
  · apply ownerParam_property131 (P := fun x => x ≠ 1)
    · intro i
      exact (main_extra_guards130 i.val).2.1
    · norm_num
  · apply ownerParam_eq_iff131
    · intro i k h
      exact Subtype.ext (main_extra_injective130 h)
    · intro i
      exact extra_not_dummy130 i.val

theorem mainOrdinary_owner131 {p b : ℕ} (f : Fin p ↪ Fin b) :
    ∀ i j, (i.val : ℂ) = ownerParam131 f (fun i => (i.val : ℂ)) (-1) j ↔ f i = j := by
  apply ownerParam_eq_iff131
  · intro i k h
    apply Fin.ext
    change (i.val : ℂ) = (k.val : ℂ) at h
    exact_mod_cast h
  · intro i h
    have h' := congrArg Complex.re h
    simp at h'
    have hnn : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
    linarith

/-- The single source budget used by the exact periodic cut. -/
theorem extra_frequency_budget131 {p b s : ℕ} (hp : 0 < p) (hpb : p ≤ b)
    (hs : 0 < s) (hsp : s < p) :
    0 < addedCount b p s ∧ addedCount b p s < b ∧
      s*b + addedCount b p s*p ≤ p*b := by
  have hpp : 1 ≤ p-s := by omega
  have hd : addedCount b p s * p ≤ b*(p-s) := Nat.div_mul_le_self _ _
  have htot : s*b+b*(p-s) = p*b := by
    rw [Nat.mul_comm b (p-s), ← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hsp)]
  refine ⟨?_, ?_, by omega⟩
  · apply Nat.div_pos
    · calc
        p ≤ b := hpb
        _ = b * 1 := (Nat.mul_one _).symm
        _ ≤ b * (p-s) := Nat.mul_le_mul_left _ hpp
    · exact hp
  · change b*(p-s)/p < b
    apply (Nat.div_lt_iff_lt_mul hp).2
    rw [Nat.mul_comm b (p-s),Nat.mul_comm b p]
    apply Nat.mul_lt_mul_of_pos_right
    · omega
    · omega

#print axioms ownerParam_eq_iff131
#print axioms mainBase_owner131
#print axioms mainExtra_owner131
#print axioms mainOrdinary_owner131
#print axioms extra_frequency_budget131
end
end RectangularH3.FortyEight.Fourier.Main
