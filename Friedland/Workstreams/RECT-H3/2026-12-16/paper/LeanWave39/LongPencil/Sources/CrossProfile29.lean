import CrossRank29
import MotionObstruction29

/-! Projected tangent profile of an actual obstruction, throughout
    all k, including k=0 and both sides of k(L+1-k)=E. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {a b c r k m H : ℕ}

theorem cross_count29 (ha : k ≤ a) (hb : k ≤ b) (hr : k ≤ r) (hh : r ≤ a*b)
    (ha0 : 2 ≤ a) :
    k*b + (a-k)*k + min (r-k) ((a-k)*(b-k)) =
    r + min (a*b-r) (k*(L a b+1-k)) := by
  have h₁ : k*b + (a-k)*k = k + k*(L a b+1-k) := by
    rw [Nat.mul_comm (a-k) k,← Nat.mul_add,show b+(a-k) = 1+(L a b+1-k) by
      unfold L;omega,Nat.mul_add,Nat.mul_one]
  have h₂ : k*b+(a-k)*k+(a-k)*(b-k)=a*b := by
    rw [Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le hb,
      ← Nat.add_mul,Nat.add_sub_of_le ha]
  omega

def CrossProfile29 (a b c H m : ℕ) : Prop :=
  ∀ k ≤ a, min (deficit a b c) (k*(L a b+1-k)) ≤ H+k*(L a b-m)

theorem cross_profile29 (hs : Strict a b c)
    (hg : Contact.Generic (fun z : TripleMarks28 (expected a b c) a b c → ℂ =>
      finrank ℂ (trueSpace28 z) = expected a b c + H ∧
      ∀ i, finrank ℂ (motion29 z i) = m)) : CrossProfile29 a b c H m := by
  intro k hk
  let r := expected a b c
  have hb := hk.trans hs.ordered₁
  have hr := hb.trans (hs.ordered₂.trans (strict_labels28 hs)).le
  have hh := (expected_pos_lt_product hs).2.le
  let t := Fin.castLEEmb hr
  let q := min (r-k) ((a-k)*(b-k))
  have hcr := cross_rank29 (q := q) t hk hb (min_le_left _ _) (min_le_right _ _)
  obtain ⟨z,⟨⟨hz,hm⟩,hR⟩,hX⟩ :=
    ((hg.and (lift_open28 (radial_independent28 hh))).and (lift_open28 hcr)).nonempty
  let T := fun i => LinearMap.range (pairMap28 (z ∘ Sum.inl) (t i))
  have hw (i) : finrank ℂ ((T i).map (trueSpace28 z).mkQ) ≤ L a b - m := by
    have hi := full_cost29 z (t i) (hR.ne_zero _) (hm (t i)).ge
    unfold L T
    omega
  have hsum : (∑ i, finrank ℂ ((T i).map (trueSpace28 z).mkQ)) ≤ k*(L a b-m) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hw i
    simpa using h
  have hbnd := hX.trans ((cross_quotient29 _ _ _ (true_radial28 z)).trans
    (Nat.add_le_add hz.le hsum))
  unfold q r at hbnd
  rw [cross_count29 hk hb hr hh (by have := hs.first;omega),Nat.add_assoc] at hbnd
  exact Nat.le_of_add_le_add_left hbnd

theorem grid_of_profile_tests29 (hs : Strict a b c)
    (tests : ∀ H m, FeasiblePair29 a b c H m → CrossProfile29 a b c H m →
      ∃ d ≤ m, PlaneTest28 a b c H d) : GridSpan a b c (expected a b c) := by
  apply grid_of_complex
  by_contra hf
  obtain ⟨H,m,hg,hm,hn⟩ := motion_obstruction29 hs hf
  obtain ⟨d,hd,ht⟩ := tests H m hg (cross_profile29 hs hm)
  exact hn d hd ht

#print axioms cross_count29
#print axioms cross_profile29
#print axioms grid_of_profile_tests29
end
end RectangularH3.FortyEight
