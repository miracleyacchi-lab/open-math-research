import ActualPivot28

/-! A shared third frame avoiding any generic choice of quotient vectors:
the frame and its sheared copy differ by the prescribed sample rows. -/
namespace RectangularH3.Four.Bins.Shape.Opposite
noncomputable section
open OneSided
open scoped BigOperators
variable {m l : ℕ} {P A : Type*} [Fintype P] [DecidableEq P]
  [AddCommGroup A] [Module ℂ A]

abbrev Third (m l : ℕ) := Fin m ⊕ Fin l
def slot (m : ℕ) (r : Fin l) : Third m l → ℂ := pAxis (.inr r)
def frame (l : ℕ) (i : Fin m) : Third m l → ℂ := pAxis (.inl i)
def shear (z : Fin m → Fin l → ℂ) (i : Fin m) : Third m l → ℂ :=
  frame l i + ∑ r, z i r • slot m r

theorem reverse_shear (z : Fin m → Fin l → ℂ) (i : Fin m) :
    frame l i = shear z i + ∑ r, z i r • (-slot m r) := by
  simp [shear,Finset.sum_neg_distrib]

variable (F : Probes ℂ A (P → ℂ) (Third m l → ℂ)) (a b c d : A)
    (t : Fin m → ℂ) (z : Fin m → Fin l → ℂ) (u : ℕ) (y Y : Fin m → P → ℂ)

theorem full_zero (hi : Function.Injective t) (hm : 0<m)
    (hy : Bilateral t z u y Y) (hY : Bilateral t z u Y y)
    (H : Annihilates F (tilted a b c t u 0) y (shear z))
    (K : Annihilates F (tilted c d a t u 0) Y (frame l))
    (E : Extra F c t u y (shear z)) (L : Extra F a t u Y (frame l))
    (p : P → ℂ) (v : Third m l → ℂ) :
    F a p v=0 ∧ F b p v=0 ∧ F c p v=0 ∧ F d p v=0 := by
  obtain ⟨hS,hW⟩ := slots_zero F a b c d t z u y Y (shear z) (frame l) (slot m)
    hi hm hy hY (fun _ => rfl) H K E
  obtain ⟨hR,hZ⟩ := slots_zero F c d a b t z u Y y (frame l) (shear z) (fun r => -slot m r)
    hi hm hY hy (reverse_shear z) K H L
  have hN (r : Fin l) : F a p (slot m r)=0 ∧ F b p (slot m r)=0 := by
    simpa using hR r p
  have hM (i : Fin m) : F a p (frame l i)=0 ∧ F b p (frame l i)=0 := by
    simpa only [shear,map_add,map_sum,map_smul,smul_eq_mul,fun r => (hN r).1,
      fun r => (hN r).2,mul_zero,Finset.sum_const_zero,add_zero] using hZ i p
  have hv (x : A) (hs : ∀ r : Fin l, F x p (slot m r)=0)
      (hw : ∀ i : Fin m, F x p (frame l i)=0) : F x p v=0 := by
    rw [p_expand v,map_sum]
    apply Finset.sum_eq_zero
    rintro (i|r) _
    · rw [map_smul,show F x p (pAxis (.inl i))=0 from hw i,smul_zero]
    · rw [map_smul,show F x p (pAxis (.inr r))=0 from hs r,smul_zero]
  exact ⟨hv a (fun r => (hN r).1) (fun i => (hM i).1),
    hv b (fun r => (hN r).2) (fun i => (hM i).2),
    hv c (fun r => (hS r p).1) (fun i => (hW i p).1),
    hv d (fun r => (hS r p).2) (fun i => (hW i p).2)⟩

#print axioms reverse_shear
#print axioms full_zero
end
end RectangularH3.Four.Bins.Shape.Opposite
