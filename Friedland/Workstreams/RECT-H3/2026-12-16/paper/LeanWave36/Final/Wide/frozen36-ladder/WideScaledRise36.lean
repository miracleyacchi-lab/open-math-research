import WideScaledRibbon36

/-! The minimum height of a valid seed automatically ensures that
an apparent width failure can be repaired by one pure slab. -/
namespace RectangularH3.Wide29
open Split26
variable {a b q p t W k : ℕ}

theorem Scaled.paid (G : Scaled a q p t W) (ht : 1≤t) (hq : 2≤q)
    (ha : 2≤a) : p≤W*q := by
  obtain ⟨y,he,_⟩ := G
  have h₁ := Nat.le_mul_of_pos_right p ht
  apply Nat.le_of_mul_le_mul_right _ (show 0<a by omega)
  calc
    _ = p*(a-2)+2*p := by
      rw [Nat.mul_comm 2 p,←Nat.mul_add,Nat.sub_add_cancel ha]
    _ ≤ p*(a-2)+q*(p*t+y) :=
      Nat.add_le_add_left (Nat.mul_le_mul hq (by omega)) _
    _ = _ := he.symm
    _ ≤ q*a*W := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = _ := by ring

theorem Scaled.pad (G : Scaled a q p t W) (hq : 0<q) (hqa : q≤a)
    (hp : q≤p) (hD : q+p≤q*a) : Scaled a q p t (W+q) := by
  obtain ⟨y,hy,g⟩ := G
  let D := q*a-p
  have hd : D+p=a*q := by rw [Nat.mul_comm a q];unfold D;omega
  have h : NatRealized a q q 0 0 D p :=
    Poles.arm_band hq hqa (by unfold D;omega) hd hp (Nat.mul_comm _ _).le
  have J := realized_nat_split a (q*t) W q (p*t) 0 0 0 y D 0 g
    (by rw [Nat.zero_add];exact pure_cross h t)
  refine ⟨y+D,?_,J⟩
  rw [Nat.mul_add _ W q,hy]
  unfold D;ring

/-- No width ≥q or width-by-q ≥p+q side conditions. The common
bound b is already available because the target is ordered. -/
theorem Scaled.rise (G : Scaled a q p t W) (ht : 1≤t) (hq : 2≤q)
    (hqa : q≤a) (hp : q≤p) (hD : q+p≤q*a) (hw : W≤b)
    (hb : a+q*k≤b) : ∃ V : ℕ, V≤b ∧ Scaled (a+q*k) q p t V := by
  by_cases hz : k=0
  · rw [hz,Nat.mul_zero,Nat.add_zero]
    exact ⟨W,hw,G⟩
  by_cases h : q≤W ∧ q+p≤W*q
  · exact ⟨W,hw,G.lift (by omega) (by omega) h.1 hp (by omega) h.2 k⟩
  have h₀ : W<a := by
    by_contra! h₁
    have h₂ := Nat.mul_le_mul_right q h₁
    rw [Nat.mul_comm a q] at h₂
    omega
  have h₃ := Nat.le_mul_of_pos_right q (show 0<k by omega)
  have h₄ := G.paid ht hq (by omega)
  have h₅ := Nat.le_mul_of_pos_right q (show 0<q by omega)
  have J := G.pad (by omega) hqa hp hD
  exact ⟨W+q,by omega,J.lift (by omega) (by omega) (by omega) hp (by omega)
    (by rw [Nat.add_mul];omega) k⟩

#print axioms Scaled.paid
#print axioms Scaled.pad
#print axioms Scaled.rise
end RectangularH3.Wide29
