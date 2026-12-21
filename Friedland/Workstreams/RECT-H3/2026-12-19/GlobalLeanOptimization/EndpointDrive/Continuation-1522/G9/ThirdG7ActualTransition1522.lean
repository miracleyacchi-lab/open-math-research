import ThirdG7DonorResidual1445
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Lean.Elab.Tactic.Omega

namespace RectangularH3.ThirdG9
open Matrix Module

private theorem option_centre_range {J W : Type*} (f : J → W) (x : W) :
    Set.range (fun a : Option J => a.elim x f) = insert x (Set.range f) := by
  ext w
  constructor
  · rintro ⟨a,rfl⟩
    cases a with
    | none => exact Set.mem_insert _ _
    | some j => exact Set.mem_insert_of_mem _ ⟨j,rfl⟩
  · intro h
    rcases Set.mem_insert_iff.mp h with rfl | ⟨j,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some j,rfl⟩

private theorem centre_append_finrank {K W J : Type*} [Field K]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (f : J → W) (x : W) [Decidable (x ∈ Submodule.span K (Set.range f))] :
    finrank K (Submodule.span K (Set.range (fun a : Option J => a.elim x f))) =
      finrank K (Submodule.span K (Set.range f)) +
        (if x ∈ Submodule.span K (Set.range f) then 0 else 1) := by
  rw [option_centre_range]
  split_ifs with hx
  · rw [Submodule.span_insert_eq_span hx, Nat.add_zero]
  · rw [Submodule.span_insert, sup_comm, Submodule.finrank_sup_span_singleton hx]

variable {K I J P A B : Type*} [Field K]
  [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]

/-- Exact rank state after adding one ordered centre to both earlier lists.
The same physically evaluated crosses supply all four kinds of pair test.
The two deductions are literal membership in prior coordinate spans, not
assigned independently. This expresses all four states in one equality. -/
theorem donor_selected_centre_transition
    (M : Matrix I J K) (r : P → I) (c : P → J) (hr : M.rank = Fintype.card P)
    (hp : (M.submatrix r c).det ≠ 0) (U : A → I → K) (V : B → J → K)
    (x : I → K) (y : J → K)
    (hprev : ∀ a b, dotProduct (U a) (M *ᵥ V b) = 0)
    (hx : ∀ b, dotProduct x (M *ᵥ V b) = 0)
    (hy : ∀ a, dotProduct (U a) (M *ᵥ y) = 0)
    (hxy : dotProduct x (M *ᵥ y) = 0) :
    let u := fun a => donorFirstCoords M c (U a)
    let v := fun b => donorDualCoords (donorSecondCoords M r c (V b))
    let x' := donorFirstCoords M c x
    let y' := donorDualCoords (donorSecondCoords M r c y)
    let X := Submodule.span K (Set.range u)
    let Y := Submodule.span K (Set.range v)
    let X' := Submodule.span K (Set.range fun a : Option A => a.elim x' u)
    let Y' := Submodule.span K (Set.range fun b : Option B => b.elim y' v)
    ∃ δx δy : Nat,
      (δx = 0 ↔ x' ∈ X) ∧ (δy = 0 ↔ y' ∈ Y) ∧
      δx ≤ 1 ∧ δy ≤ 1 ∧
      finrank K (LinearMap.range (g7EvalBeforeQuot X' Y')) =
        M.rank - (finrank K X + δx) - (finrank K Y + δy) := by
  classical
  dsimp only
  let u := fun a => donorFirstCoords M c (U a)
  let v := fun b => donorDualCoords (donorSecondCoords M r c (V b))
  let x' := donorFirstCoords M c x
  let y' := donorDualCoords (donorSecondCoords M r c y)
  refine ⟨if x' ∈ Submodule.span K (Set.range u) then 0 else 1,
    if y' ∈ Submodule.span K (Set.range v) then 0 else 1, ?_, ?_, ?_, ?_, ?_⟩
  · change ((if x' ∈ Submodule.span K (Set.range u) then 0 else 1) = 0 ↔ x' ∈ Submodule.span K (Set.range u))
    split_ifs with hx
    · simp [hx]
    · simp [hx]
  · change ((if y' ∈ Submodule.span K (Set.range v) then 0 else 1) = 0 ↔ y' ∈ Submodule.span K (Set.range v))
    split_ifs with hy
    · simp [hy]
    · simp [hy]
  · split_ifs <;> omega
  · split_ifs <;> omega
  · have hnext (a : Option A) (b : Option B) :
        dotProduct (a.elim x U) (M *ᵥ b.elim y V) = 0 := by
      cases a <;> cases b <;> first | exact hxy | exact hx _ | exact hy _ | exact hprev _ _
    have h := donor_literal_residual_rank M r c hr hp
      (fun a : Option A => a.elim x U) (fun b : Option B => b.elim y V) hnext
    have hU : (fun a : Option A => donorFirstCoords M c (a.elim x U)) =
        (fun a : Option A => a.elim x' u) := funext fun a => by cases a <;> rfl
    have hV : (fun b : Option B => donorDualCoords (donorSecondCoords M r c (b.elim y V))) =
        (fun b : Option B => b.elim y' v) := funext fun b => by cases b <;> rfl
    dsimp only at h
    rw [hU,hV, centre_append_finrank, centre_append_finrank] at h
    exact h

#print axioms donor_selected_centre_transition
end RectangularH3.ThirdG9
