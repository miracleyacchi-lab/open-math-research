import SharedSpineFullMultibatchLiteral
import Mathlib.LinearAlgebra.Pi
namespace RectangularH3.SharedSpine
open LinearMap Module
variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]
noncomputable def shiftBlockwiseCore (n : D → ℕ)
    (ξ η : ∀ g, Fin (n g+1) → K) :
    ((g : D) → ShiftBlockRaw K (n g)) →ₗ[K] ((g : D) → Fin (n g+2) → K) :=
  LinearMap.pi fun g => (shiftBlockCore (ξ g) (η g)).comp (LinearMap.proj g)

set_option maxHeartbeats 900000 in
theorem shiftBlockwiseCore_factored_basis (n : D → ℕ)
    (ξ η : ∀ g, Fin (n g+1) → K)
    (hξ : ∀ g (j : Fin (n g)), ξ g j.succ ≠ ξ g j.castSucc)
    (hη : ∀ g (j : Fin (n g)), η g j.castSucc ≠ η g j.succ) :
    let v := fun (t : Σ g, Fin (n g+1) ⊕ Fin (n g)) =>
      Pi.single t.1 (Sum.elim (shiftBlockOrdinary (ξ t.1) (η t.1))
        (shiftBlockAdjacent (ξ t.1) (η t.1)) t.2)
    LinearIndependent K v ∧
    Submodule.span K (Set.range v) = (shiftBlockwiseCore n ξ η).ker ∧
    Function.Surjective (shiftBlockwiseCore n ξ η) := by
  classical
  dsimp only
  let R (g : D) := Sum.elim (shiftBlockOrdinary (ξ g) (η g))
    (shiftBlockAdjacent (ξ g) (η g))
  let P := shiftBlockwiseCore n ξ η
  let T (g : D) := (shiftBlockCore (ξ g) (η g)).ker
  have hS (g : D) : Submodule.span K (Set.range (R g)) = T g :=
    shiftBlockRadials_span_exact_kernel (ξ g) (η g) (hξ g) (hη g)
  let B (g : D) : Basis (Fin (n g+1) ⊕ Fin (n g)) K (T g) :=
    (Basis.span (shiftBlockRadials_independent (ξ g) (η g) (hξ g) (hη g))).map
      (LinearEquiv.ofEq _ _ (hS g))
  let e : ((g : D) → T g) ≃ₗ[K] P.ker := {
    toFun := fun v => ⟨fun g => (v g).1, funext fun g => (v g).2⟩
    invFun := fun v g => ⟨v.1 g, congrFun v.2 g⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let b := (Pi.basis B).map e
  have hb (t : Σ g, Fin (n g+1) ⊕ Fin (n g)) :
      (b t).val = Pi.single t.1 (R t.1 t.2) := by
    funext g
    have he : (b t).val g = ((Pi.single t.1 (B t.1 t.2) : (g : D) → T g) g).val := by
      change ((Pi.basis B) t g).val = _
      rw [Pi.basis_apply]
    rw [he]
    by_cases hh : g = t.1
    · subst g
      simp only [Pi.single_eq_same]
      change ((Basis.span (shiftBlockRadials_independent (ξ t.1) (η t.1) (hξ t.1) (hη t.1))) t.2).val = _
      exact Basis.coe_span_apply _ _
    · simp [Pi.single_eq_of_ne hh]
  have hv : (fun t : Σ g, Fin (n g+1) ⊕ Fin (n g) =>
      Pi.single t.1 (R t.1 t.2)) = P.ker.subtype ∘ b := funext fun t => (hb t).symm
  change LinearIndependent K (fun (t : Σ g, Fin (n g+1) ⊕ Fin (n g)) => (Pi.single t.1 (R t.1 t.2) : (g : D) → ShiftBlockRaw K (n g))) ∧
    Submodule.span K (Set.range (fun (t : Σ g, Fin (n g+1) ⊕ Fin (n g)) => (Pi.single t.1 (R t.1 t.2) : (g : D) → ShiftBlockRaw K (n g)))) = P.ker ∧
    Function.Surjective P
  rw [hv]
  refine ⟨?_,?_,?_⟩
  · have hh := b.linearIndependent.map' P.ker.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    exact hh
  · have hh := congrArg (Submodule.map P.ker.subtype) b.span_eq
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,Submodule.range_subtype] at hh
    exact hh
  · intro z
    choose q hq using fun g => shiftBlockCore_surjective (ξ g) (η g) (z g)
    exact ⟨q,funext hq⟩

#print axioms shiftBlockwiseCore_factored_basis
end RectangularH3.SharedSpine
