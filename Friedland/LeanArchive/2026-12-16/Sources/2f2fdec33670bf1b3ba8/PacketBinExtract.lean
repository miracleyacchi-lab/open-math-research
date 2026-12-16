import PacketBinMoments

/-!
# Extraction of the final included position

The same matrix W supplies every marker. Taking its inverse columns
rather than forming the quotient polynomial makes the vanishing
outside the window and the exponent inside it literal equalities.
-/
namespace RectangularH3.Packet.Bin
open Matrix Finset

noncomputable section

variable {m : ℕ}

structure Markers (t : Fin m → ℂ) where
  weights : Fin m → ℂ
  inv : Fin m → Fin m → ℂ
  unit : IsUnit (moments t weights)
  recover : ∀ k, (moments t weights).mulVec (inv k) = Pi.single k 1
  low : ∀ a k : Fin m, k ≤ a →
    (∑ i, moments t weights a i * t i ^ k.val) = if k=a then 1 else 0

theorem marker_exists {t : Fin m → ℂ} (ht : Function.Injective t) :
    Nonempty (Markers t) := by
  obtain ⟨w,hw,hl⟩ := build_moments ht
  choose y hy using fun k : Fin m =>
    (Matrix.mulVec_surjective_iff_isUnit.mpr hw) (Pi.single k 1)
  exact ⟨w,y,hw,hy,hl⟩

variable {t : Fin m → ℂ} (M : Markers t)

theorem Markers.kernel (a : Fin m) (ha : 0 < a.val) :
    ∑ i, moments t M.weights a i = 0 := by
  let k : Fin m := ⟨0,by omega⟩
  have hk : k < a := ha
  simpa only [k,pow_zero,mul_one,if_neg hk.ne] using M.low a k hk.le

def Markers.read (a : Fin m) (u : ℕ) (y : ℂ) (Y : Fin m → ℂ) :=
  ∑ i, moments t M.weights a i * dd (t i) y u * Y i

theorem Markers.read_inv (a k : Fin m) (u : ℕ) (hu : u≤a.val+1) (y : ℂ) :
    M.read a u y (M.inv k) =
      if k.val ≤ a.val ∧ a.val-k.val<u then y^(u-1-(a.val-k.val)) else 0 := by
  unfold Markers.read
  rw [window _ _ _ _ _ hu]
  simp only [M.recover,Pi.single_apply]
  by_cases h : k.val ≤ a.val ∧ a.val-k.val<u
  · rw [if_pos h]
    have he : down a (a.val-k.val) = k := Fin.ext (by simp only [down]; omega)
    rw [Finset.sum_eq_single_of_mem (a.val-k.val) (mem_range.mpr h.2)]
    · simp [he]
    intro l hl hne
    have h₁ := mem_range.mp hl
    have h₂ : down a l ≠ k := by
      intro h'
      have h₃ := congrArg Fin.val h'
      simp only [down] at h₃
      omega
    simp [h₂]
  rw [if_neg h]
  apply Finset.sum_eq_zero
  intro l hl
  have h₁ := mem_range.mp hl
  have h₂ : down a l ≠ k := by
    intro h'
    have h₃ := congrArg Fin.val h'
    simp only [down] at h₃
    omega
  simp [h₂]

theorem Markers.read_low (a k : Fin m) (u : ℕ) (hk : k.val+u≤a.val+1) (y : ℂ) :
    M.read a u y (fun i => (t i)^k.val) = 0 := by
  unfold Markers.read
  rw [window _ _ _ _ _ (by omega)]
  apply Finset.sum_eq_zero
  intro l hl
  have hle := mem_range.mp hl
  have hlt : k < down a l := by
    simp only [Fin.lt_def,down]
    omega
  rw [Matrix.mulVec_apply_eq_sum,M.low _ _ hlt.le,if_neg hlt.ne,mul_zero]

end
#print axioms marker_exists
#print axioms Markers.read_inv
#print axioms Markers.read_low
end RectangularH3.Packet.Bin
