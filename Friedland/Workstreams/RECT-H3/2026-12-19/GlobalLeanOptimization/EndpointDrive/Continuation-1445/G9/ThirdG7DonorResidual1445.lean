import ThirdG7DonorCoordinates1445
import ThirdG7ResidualRank1422
import ThirdG7ActualDiagonal1331

namespace RectangularH3.ThirdG9
open Matrix Module
variable {K : Type*} [Field K] {I J P A B : Type*}
  [Fintype I] [Fintype J] [Fintype P] [DecidableEq P]

def donorDualCoords (v : P → K) : Dual K (P → K) where
  toFun u := dotProduct u v
  map_add' u w := add_dotProduct u w v
  map_smul' a u :=
    smul_dotProduct a u v

omit [Fintype I] in
theorem donor_effective_dual_surj (M : Matrix I J K) (r : P → I) (c : P → J)
    (hp : (M.submatrix r c).det ≠ 0) :
    Function.Surjective (fun y => donorDualCoords (donorSecondCoords M r c y)) := by
  intro L
  obtain ⟨y,hy⟩ := donor_second_coords_surj M r c hp (g7LinearCoeffs L)
  refine ⟨y,?_⟩
  change donorDualCoords (donorSecondCoords M r c y) = L
  rw [hy]
  apply LinearMap.ext
  intro x
  change dotProduct x (g7LinearCoeffs L) = L x
  rw [g7_diagonal_in_actual_frame]
  exact dotProduct_comm _ _

/-- Test a literal original first factor against every earlier second
centre, equivalently test its pivot image against their entire span. -/
theorem donor_first_annihilator_read (M : Matrix I J K)
    (r : P → I) (c : P → J) (hr : M.rank = Fintype.card P)
    (hp : (M.submatrix r c).det ≠ 0) (V : B → J → K) (x : I → K) :
    donorFirstCoords M c x ∈
      (Submodule.span K (Set.range fun b => donorDualCoords (donorSecondCoords M r c (V b)))).dualCoannihilator
      ↔ ∀ b, dotProduct x (M *ᵥ V b) = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h b
    rw [donor_coords_literal_eval M r c hr hp]
    exact h _ (Submodule.subset_span ⟨b,rfl⟩)
  · intro h
    have hs : Submodule.span K (Set.range fun b =>
        donorDualCoords (donorSecondCoords M r c (V b))) ≤
        (Module.Dual.eval K (P → K) (donorFirstCoords M c x)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,rfl⟩
      exact LinearMap.mem_ker.mpr ((donor_coords_literal_eval M r c hr hp x (V b)).symm.trans (h b))
    exact fun f hf => LinearMap.mem_ker.mp (hs hf)

theorem donor_second_annihilator_read (M : Matrix I J K)
    (r : P → I) (c : P → J) (hr : M.rank = Fintype.card P)
    (hp : (M.submatrix r c).det ≠ 0) (U : A → I → K) (y : J → K) :
    donorDualCoords (donorSecondCoords M r c y) ∈
      (Submodule.span K (Set.range fun a => donorFirstCoords M c (U a))).dualAnnihilator
      ↔ ∀ a, dotProduct (U a) (M *ᵥ y) = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h a
    rw [donor_coords_literal_eval M r c hr hp]
    exact h _ (Submodule.subset_span ⟨a,rfl⟩)
  · intro h
    have hs : Submodule.span K (Set.range fun a => donorFirstCoords M c (U a)) ≤
        (donorDualCoords (donorSecondCoords M r c y)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact LinearMap.mem_ker.mpr ((donor_coords_literal_eval M r c hr hp (U a) y).symm.trans (h a))
    exact fun x hx => LinearMap.mem_ker.mp (hs hx)

/-- Consume the actual prior-centre rank theorem on the same retained labels
of the original matrix. The rank assumption is only the pivot stratum. -/
theorem donor_literal_residual_rank (M : Matrix I J K)
    (r : P → I) (c : P → J) (hr : M.rank = Fintype.card P)
    (hp : (M.submatrix r c).det ≠ 0) (U : A → I → K) (V : B → J → K)
    (h : ∀ a b, dotProduct (U a) (M *ᵥ V b) = 0) :
    let X := Submodule.span K (Set.range fun a => donorFirstCoords M c (U a))
    let Y := Submodule.span K (Set.range fun b => donorDualCoords (donorSecondCoords M r c (V b)))
    finrank K (LinearMap.range (g7EvalBeforeQuot X Y)) =
      M.rank - finrank K X - finrank K Y := by
  dsimp only
  have hh (a : A) (b : B) :
      donorDualCoords (donorSecondCoords M r c (V b)) (donorFirstCoords M c (U a)) = 0 :=
    (donor_coords_literal_eval M r c hr hp (U a) (V b)).symm.trans (h a b)
  have hdim := g7_actual_prior_residual_rank
    (fun a => donorFirstCoords M c (U a))
    (fun b => donorDualCoords (donorSecondCoords M r c (V b))) hh
  simpa [Module.finrank_pi, hr] using hdim

#print axioms donor_effective_dual_surj
#print axioms donor_first_annihilator_read
#print axioms donor_second_annihilator_read
#print axioms donor_literal_residual_rank
end RectangularH3.ThirdG9
