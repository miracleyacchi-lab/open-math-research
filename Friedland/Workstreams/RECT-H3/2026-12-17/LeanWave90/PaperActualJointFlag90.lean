import PaperJointFlagChart90
import PaperPhysicalCellSplit90

/-! Pointwise coverage for actual physical records annihilated by the
cell tests. Both arms of a shared cell act on the same record vector. -/
namespace RectangularH3.Paper
open MvPolynomial Matrix
open scoped Matrix
variable {K I C : Type} [Field K] [Fintype C] [DecidableEq C]
variable {P F : C → Type} [∀ c, Fintype (P c)] [∀ c, DecidableEq (P c)]
  [∀ c, Fintype (F c)]
variable {J L O E : Type} [Fintype L] [DecidableEq L] [Fintype E]

theorem actual_joint_flag_covers90
    (W : ∀ c, Matrix (P c) E (MvPolynomial I K))
    (split : ∀ c, P c ⊕ F c ≃ E)
    (v : ∀ c, F c → MvPolynomial I K)
    (M : Matrix J L (MvPolynomial I K)) (e : L ↪ J) (pick : O → J × L)
    (x : I → K) (z : C → E → K)
    (hfree : ∀ c, aeval x ∘ v c = z c ∘ split c ∘ Sum.inr)
    (htest : ∀ c, (W c).map (aeval x) *ᵥ z c = 0) :
    let A := fun c => (W c).submatrix id (split c ∘ Sum.inl)
    let B := fun c => (W c).submatrix id (split c ∘ Sum.inr)
    ∀ h : aeval x (jointFlagDen90 A M e) ≠ 0,
      specialize80 _ x h ∘ jointFlagCoordinates90 A B v M e pick =
        Sum.elim (fun (j : Σ c, P c ⊕ F c) => z j.1 (split j.1 j.2))
          (fun j => ((M.map (aeval x))*(((M.map (aeval x)).submatrix e id)⁻¹)) (pick j).1 (pick j).2) := by
  dsimp
  intro h
  have hs (c) :
      ((W c).submatrix id (split c ∘ Sum.inl)).map (aeval x) *ᵥ
          (z c ∘ split c ∘ Sum.inl) +
        ((W c).submatrix id (split c ∘ Sum.inr)).map (aeval x) *ᵥ
          (aeval x ∘ v c) = 0 := by
    rw [hfree c,physical_cell_split90,htest c]
  rw [joint_flag_chart_covers90 _ _ v M e pick x h (fun c => z c ∘ split c ∘ Sum.inl) hs]
  funext j
  rcases j with ⟨c,i|l⟩ | j
  · rfl
  · exact congrFun (hfree c) l
  · rfl

#print axioms actual_joint_flag_covers90
end RectangularH3.Paper
