import G29OneTargetCoordinateChart

namespace RectangularH3.G29OneTarget
open Matrix MvPolynomial

noncomputable def imageMatrix {I : Type*} {k : Nat} (q : I × Fin k → ℂ) :
    Matrix (Fin k) I ℂ := Matrix.of fun l t => q (t,l)

theorem donor_restriction_chart {I A : Type*} [Fintype I] [Fintype A] {k : Nat}
    (W : Matrix I A ℂ) (hW : Function.Injective W.mulVec)
    (hfit : Fintype.card A ≤ k) :
    RectangularH3.Packet.Chart (fun q : I × Fin k → ℂ =>
      Function.Injective (imageMatrix q * W).mulVec) := by
  classical
  let e := Fintype.equivFin A
  let u : Fin (Fintype.card A) → I → ℂ := fun j => W.col (e.symm j)
  have hu : LinearIndependent ℂ u := (Matrix.mulVec_injective_iff.mp hW).comp _ e.symm.injective
  let empty : ∀ (_ : Unit), Fin 0 → Fin k → ℂ := fun _ => Fin.elim0
  have hempty : ∀ a, LinearIndependent ℂ (empty a) := fun _ => linearIndependent_empty_type
  have hh := donor_common_coordinate_chart (A := Unit) (k := k) (fun _ => 0)
      (fun _ => Fintype.card A) empty (fun _ => u) hempty (fun _ => hu)
      (fun _ => by simpa using hfit)
  apply hh.mono
  intro q h
  have h' := h ()
  rw [Matrix.mulVec_injective_iff]
  have H : (imageMatrix q * W).col = fun j => (imageMatrix q).mulVec (W.col j) := by
    funext j i
    rfl
  rw [H]
  let f : A → Fin (0+Fintype.card A) := fun a => Fin.natAdd 0 (e a)
  have hf : Function.Injective f := by
    intro a b hab
    apply e.injective
    apply Fin.ext
    simpa [f] using congrArg (fun z : Fin (0+Fintype.card A) => z.val) hab
  have heq : (fun j => (imageMatrix q).mulVec (W.col j)) =
      (Fin.append (empty ()) (fun j => (imageMatrix q).mulVec (u j))) ∘ f := by
    funext j
    change _ = Fin.append (empty ()) (fun j => (imageMatrix q).mulVec (u j)) (Fin.natAdd 0 (e j))
    rw [Fin.append_right]
    simp [u]
  rw [heq]
  exact h'.comp f hf

/-- Both the propagation map and the kernel-separating columns can be
imposed alongside all occupied coordinates on exactly the same matrix. -/
theorem donor_chart_with_propagation {I A J : Type*} [Fintype I] [Fintype A]
    [Fintype J] {k : Nat}
    (n m : A → Nat) (old : ∀ a, Fin (n a) → Fin k → ℂ)
    (coef : ∀ a, Fin (m a) → I → ℂ)
    (ho : ∀ a, LinearIndependent ℂ (old a))
    (hc : ∀ a, LinearIndependent ℂ (coef a))
    (hfit : ∀ a, n a+m a≤k)
    (S : Matrix I (Fin k) ℂ) (hS : Function.Injective S.mulVec)
    (W : Matrix I J ℂ) (hW : Function.Injective W.mulVec) (hwk : Fintype.card J≤k) :
    RectangularH3.Packet.Chart (fun q : I × Fin k → ℂ =>
       (∀ a, LinearIndependent ℂ (Fin.append (old a)
         (fun j => (imageMatrix q).mulVec (coef a j)))) ∧
       Function.Surjective (imageMatrix q).mulVec ∧
       Function.Injective (imageMatrix q * W).mulVec) := by
  have hs := donor_restriction_chart (k := k) S hS (by simp)
  have h := (donor_common_coordinate_chart n m old coef ho hc hfit).pair
    (hs.pair (donor_restriction_chart (k := k) W hW hwk))
  apply h.mono
  intro q hq
  refine ⟨hq.1, ?_, hq.2.2⟩
  have hTS : Function.Surjective (imageMatrix q * S).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      (Matrix.mulVec_injective_iff_isUnit.mp hq.2.1)
  intro v
  obtain ⟨u,hu⟩ := hTS v
  exact ⟨S.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

#print axioms donor_restriction_chart
#print axioms donor_chart_with_propagation
end RectangularH3.G29OneTarget
