import PaperActualJointFlag90

/-! A local incidence chart with too few parameters gives a literal
polynomial relation on the actual record and retained support outputs. -/
namespace RectangularH3.Paper
open MvPolynomial Matrix
open scoped Matrix
variable {K I C : Type} [Field K] [Fintype I] [Fintype C] [DecidableEq C]
variable {P F : C → Type} [∀ c, Fintype (P c)] [∀ c, DecidableEq (P c)]
  [∀ c, Fintype (F c)]
variable {J L O E : Type} [Fintype L] [DecidableEq L] [Fintype E] [Fintype O]

theorem actual_joint_flag_thin90
    (W : ∀ c, Matrix (P c) E (MvPolynomial I K))
    (split : ∀ c, P c ⊕ F c ≃ E)
    (v : ∀ c, F c → MvPolynomial I K)
    (M : Matrix J L (MvPolynomial I K)) (e : L ↪ J) (pick : O → J × L)
    (hsize : Fintype.card I < Fintype.card ((Σ c, P c ⊕ F c) ⊕ O)) :
    let A := fun c => (W c).submatrix id (split c ∘ Sum.inl)
    jointFlagDen90 A M e ≠ 0 →
    ∃ p : MvPolynomial ((Σ c, P c ⊕ F c) ⊕ O) K, p ≠ 0 ∧
       ∀ (x : I → K) (_h : aeval x (jointFlagDen90 A M e) ≠ 0) (z : C → E → K),
       (∀ c, aeval x ∘ v c = z c ∘ split c ∘ Sum.inr) →
       (∀ c, (W c).map (aeval x) *ᵥ z c = 0) →
       aeval (Sum.elim (fun (j : Σ c, P c ⊕ F c) => z j.1 (split j.1 j.2))
          (fun j => ((M.map (aeval x))*(((M.map (aeval x)).submatrix e id)⁻¹)) (pick j).1 (pick j).2)) p = 0 := by
  dsimp only
  intro hD
  let A := fun c => (W c).submatrix id (split c ∘ Sum.inl)
  let B := fun c => (W c).submatrix id (split c ∘ Sum.inr)
  obtain ⟨p,hp,hvanish⟩ :=
    thin_principal80 _ hD (jointFlagCoordinates90 A B v M e pick) hsize
  refine ⟨p,hp,fun x hx z hf ht => ?_⟩
  rw [← actual_joint_flag_covers90 W split v M e pick x z hf ht hx]
  exact hvanish x hx

#print axioms actual_joint_flag_thin90
end RectangularH3.Paper
