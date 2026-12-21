import ThirdG9ActualSpecialPureBudget0245
import ThirdG8OriginalStarPlacement0245
import ThirdG8ActualProjection0134

namespace RectangularH3.ThirdG9
open Matrix MvPolynomial
open scoped BigOperators
variable {K I J C : Type*} [Field K] [Fintype I] [Fintype J] [Fintype C] {s : ℕ}

/-- The ordinary special-source obstruction is excluded for all ranks
on one original raw open. This is the unbridged receiver with the
literal original one-star placement and actual radial/cross counts.
No separate choice of a good raw point is made per rank. -/
theorem g9_actual_special_pure_common0245
    (part : ℕ → C) (slot : G8OriginalStarPlacement0245 s part) (t q D : ℕ)
    (ht : 6≤t) (hq : 1≤q) (htq : q+2≤t)
    (hA : t+q+1≤Fintype.card I) (hAB : Fintype.card I≤Fintype.card J)
    (hArea : s+D=Fintype.card I*Fintype.card J)
    (hDemand : (D:ℤ)=(q:ℤ)*((Fintype.card I:ℤ)+Fintype.card J-q-1))
    (hLegal : ∀ b, (g8_original_star_shape0245 part slot b).legal (max 3 q+1))
    (hEdges : D≤2*(∑ b, (g8_original_star_shape0245 part slot b).degree)) :
    let Raw := (Fin s × I) ⊕ (Fin s × J)
    ∃ Q : MvPolynomial Raw K, Q≠0 ∧ ∀ (z : Raw → K),
      eval z Q ≠ 0 →
      ∀ M : Matrix I J K,
        let X := fun a i => z (.inl (a,i))
        let Y := fun a j => z (.inr (a,j))
        G7OriginalDiagonal M X Y →
        G7OriginalBlockStar M part (g8_original_star_selector0245 part slot) X Y → M=0 := by
  classical
  dsimp only
  let A := Fintype.card I
  let B := Fintype.card J
  let Raw := (Fin s × I) ⊕ (Fin s × J)
  let IX := {r : Fin (A+1) // 0<r.val}
  let sel := g8_original_star_selector0245 part slot
  let shape := g8_original_star_shape0245 part slot
  have hRank (R : IX) :
      ∃ Q : MvPolynomial Raw K, Q≠0 ∧
        ∀ (z : Raw→K) (M : Matrix I J K), M.rank=R.val.val →
          G7OriginalDiagonal M (fun a i => z (.inl (a,i))) (fun a j => z (.inr (a,j))) →
          G7OriginalBlockStar M part sel (fun a i => z (.inl (a,i))) (fun a j => z (.inr (a,j))) →
          eval z Q=0 := by
    let r := R.val.val
    have hRA : r≤A := Nat.lt_succ_iff.mp R.val.isLt
    have hStrict := g9_actual_special_pure_strict_budget0245 part sel shape A B t q D r
      ht hq htq hA hAB R.property hRA hArea hDemand
      (g8_original_star_shape_flags0245 part slot) hLegal hEdges
    obtain ⟨e,q',hq',hQ⟩ :=
      g8_actual_ordinary_projector_of_dp_margin0134 r s R.property part sel
        (fun (_ : Matrix I J K) _ _ => True) hStrict
    refine ⟨rename e.symm q',?_ ,?_⟩
    · intro hz
      apply hq'
      apply rename_injective _ e.symm.injective
      simpa using hz
    · intro z M hr hD hS
      rw [eval_rename]
      have hh := hQ M (fun a i => z (.inl (a,i))) (fun a j => z (.inr (a,j))) hr hD hS trivial
      have he : z ∘ e.symm =
          (fun i => Sum.elim (fun p : Fin s × I => z (.inl (p.1,p.2)))
            (fun p : Fin s × J => z (.inr (p.1,p.2))) (e.symm i)) := by
        funext i
        change z (e.symm i) = _
        rcases e.symm i with p|p <;> cases p <;> rfl
      rw [he]
      exact hh
  choose q' hq' hQ using hRank
  let Q : MvPolynomial Raw K := ∏ R : IX, q' R
  refine ⟨Q,Finset.prod_ne_zero_iff.mpr (fun i _ => hq' i),?_⟩
  intro z hz M hD hS
  by_cases h0 : M.rank = 0
  · have hSpan : Module.finrank K (Submodule.span K (Set.range M.col)) = 0 := by
      rw [← M.rank_eq_finrank_span_cols]
      exact h0
    rw [Submodule.finrank_eq_zero] at hSpan
    ext i j
    have hm : M.col j ∈ Submodule.span K (Set.range M.col) := Submodule.subset_span ⟨j,rfl⟩
    rw [hSpan] at hm
    exact congrFun ((Submodule.mem_bot K).mp hm) i
  · let R : IX := ⟨⟨M.rank,Nat.lt_succ_of_le M.rank_le_card_height⟩,Nat.pos_of_ne_zero h0⟩
    have he := hQ R z M rfl hD hS
    have hn : eval z (q' R) ≠ 0 := by
      intro hR
      apply hz
      rw [show Q = ∏ c : IX, q' c from rfl,map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ R) hR
    exact (hn he).elim

#print axioms g9_actual_special_pure_common0245
end RectangularH3.ThirdG9
