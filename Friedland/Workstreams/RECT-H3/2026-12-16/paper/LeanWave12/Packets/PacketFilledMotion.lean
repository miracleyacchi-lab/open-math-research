import PacketMixedSuppression

namespace RectangularH3.Packet
noncomputable section
variable {a b c r : ℕ}

/-- The same literal motion realizes a filled star's two color classes
at all evaluations. Other centers and same-color pairs are dead. -/
def starMotion (root : Fin r → Bool) (dir : ListOf r a) : ListOf r a :=
  fun i => if root i then dir i else 0

theorem same_color_zero (y : ListOf r b) (z : ListOf r c) (s d : Fin r → ℂ)
    (root : Fin r → Bool) (dir : ListOf r a)
    (i j : Fin r) (he : d j=d i → dir j=dir i)
    (hc : d j=d i → root j=root i) :
    innerDrift y z s (starMotion root dir) d i j=0 := by
  by_cases h : d j=d i
  · have hz : box (0 : Coords a) (y j) (z i) = 0 := by funext p; simp [box]
    simp [innerDrift,h,drift,starMotion,he h,hc h,hz]
  · simp [innerDrift,h]

theorem opposite_color_product (y : ListOf r b) (z : ListOf r c)
    (s d : Fin r → ℂ) (root : Fin r → Bool) (dir : ListOf r a)
    (i j : Fin r) (hd : d j=d i) (he : dir j=dir i)
    (hc : root j ≠ root i) (hs : s j≠s i) :
    ∃ α : ℂ, α≠0 ∧
      innerDrift y z s (starMotion root dir) d i j =
        α • box (dir i) (y j) (z i) := by
  cases hj : root j <;> cases hi : root i
  · exact (hc (hj.trans hi.symm)).elim
  · refine ⟨-(s j-s i)⁻¹,neg_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hs)),?_⟩
    simp only [innerDrift,if_pos hd,drift,starMotion,hj,hi,Bool.false_eq_true,if_false,if_true,zero_sub]
    have hh : box (-dir i) (y j) (z i) = -box (dir i) (y j) (z i) := by
      funext p; simp [box]
    rw [hh,smul_neg,neg_smul]
  · refine ⟨(s j-s i)⁻¹,inv_ne_zero (sub_ne_zero.mpr hs),?_⟩
    simp [innerDrift,hd,drift,starMotion,hj,hi,he]
  · exact (hc (hj.trans hi.symm)).elim

#print axioms opposite_color_product
end
end RectangularH3.Packet
