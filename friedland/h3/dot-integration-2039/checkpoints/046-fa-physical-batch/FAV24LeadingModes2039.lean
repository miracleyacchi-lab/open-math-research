import FAV24PacketLeading2039

namespace RectangularH3.FA2039S
noncomputable section

def normLead2039 (α₁ α₂ β₁ β₂ A B : ℕ) (x y : ℂ) : ℂ :=
  (0:ℂ)^(B+min α₁ α₂-(A+min β₁ β₂)) *
    (normDiff α₁ α₂ x y 0/normDiff β₁ β₂ 1 1 0)

lemma normLead_strict2039 (α₁ α₂ β₁ β₂ A B : ℕ) (x y : ℂ)
    (strict : A+min β₁ β₂<B+min α₁ α₂) :
    normLead2039 α₁ α₂ β₁ β₂ A B x y=0 := by
  have nz : B+min α₁ α₂-(A+min β₁ β₂)≠0 := by omega
  simp [normLead2039,zero_pow nz]

lemma normLead_equal2039 (α₁ α₂ β₁ β₂ A B : ℕ) (x y : ℂ)
    (eq : A+min β₁ β₂=B+min α₁ α₂) :
    normLead2039 α₁ α₂ β₁ β₂ A B x y =
      normDiff α₁ α₂ x y 0/normDiff β₁ β₂ 1 1 0 := by
  simp [normLead2039,eq]

/-- Main pairs and earlier terminal pairs: opposite exponent order
gives the negative direction of the smaller ordinal, with exact sign. -/
theorem normLead_opposite2039 (α₁ α₂ β₁ β₂ A B : ℕ) (x y : ℂ)
    (ha : α₁<α₂) (hb : β₂<β₁) (eq : A+β₂=B+α₁) :
    normLead2039 α₁ α₂ β₁ β₂ A B x y= -x := by
  rw [normLead_equal2039 _ _ _ _ _ _ _ _
      (by simpa [min_eq_left ha.le,min_eq_right hb.le] using eq)]
  simp [normDiff_zero_lt ha,normDiff_zero_gt hb,div_neg]

/-- For the opposite orientation the same physical smaller ordinal gives
the same negative direction, not a changed receiving coordinate. -/
theorem normLead_opposite_rev2039 (α₁ α₂ β₁ β₂ A B : ℕ) (x y : ℂ)
    (ha : α₂<α₁) (hb : β₁<β₂) (eq : A+β₁=B+α₂) :
    normLead2039 α₁ α₂ β₁ β₂ A B x y= -y := by
  rw [normLead_equal2039 _ _ _ _ _ _ _ _
      (by simpa [min_eq_right ha.le,min_eq_left hb.le] using eq)]
  simp [normDiff_zero_gt ha,normDiff_zero_lt hb]

/-- At a terminal evaluation, every main term has precisely the same
leading positive terminal direction. -/
theorem normLead_same_rev2039 (α₁ α₂ β₁ β₂ A B : ℕ) (x y : ℂ)
    (ha : α₂<α₁) (hb : β₂<β₁) (eq : A+β₂=B+α₂) :
    normLead2039 α₁ α₂ β₁ β₂ A B x y=y := by
  rw [normLead_equal2039 _ _ _ _ _ _ _ _
      (by simpa [min_eq_right ha.le,min_eq_right hb.le] using eq)]
  simp [normDiff_zero_gt ha,normDiff_zero_gt hb]

/-- Explicit main and tail slope strictness for positive paper ordinals. -/
lemma mainOrder2039 (N P q k j u : ℕ) (hj : j<u) (hu : u≤k) :
    mainVel2039 N q j<mainVel2039 N q u ∧
    mainSlope2039 N P q k u<mainSlope2039 N P q k j := by
  unfold mainVel2039 mainSlope2039
  omega

lemma tailOrder2039 (N P q j h : ℕ) (hN : 0<N) (hP : 0<P)
    (hj : j<h) (hh : h≤q) :
    tailVel2039 N j<tailVel2039 N h ∧
    tailSlope2039 N P q h<tailSlope2039 N P q j := by
  unfold tailVel2039 tailSlope2039
  exact ⟨Nat.mul_lt_mul_of_pos_left hj hN,
    Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hN hP)⟩

lemma mixedOrder2039 (N P q k j h : ℕ) (hN : 0<N) (hP : 0<P)
    (hh : 1≤h) (hq : h≤q) :
    tailVel2039 N h<mainVel2039 N q j ∧
    tailSlope2039 N P q h<mainSlope2039 N P q k j := by
  unfold mainVel2039 tailVel2039 mainSlope2039 tailSlope2039
  have av := Nat.mul_lt_mul_of_pos_left (show h<q+1 by omega) hN
  have bv := Nat.mul_lt_mul_of_pos_left (show q-h<q by omega) (Nat.mul_pos hN hP)
  omega

#print axioms normLead_opposite2039
#print axioms normLead_opposite_rev2039
#print axioms normLead_same_rev2039
#print axioms normLead_strict2039
#print axioms mainOrder2039
#print axioms mixedOrder2039
#print axioms tailOrder2039
end
end RectangularH3.FA2039S
