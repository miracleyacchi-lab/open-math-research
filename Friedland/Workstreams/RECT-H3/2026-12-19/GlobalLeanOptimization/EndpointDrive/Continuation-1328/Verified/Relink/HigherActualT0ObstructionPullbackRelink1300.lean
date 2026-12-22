import HigherActualT0RecordLoadsRelink1300
import HigherActualHeightSlotsRelink1300
import Mathlib.Algebra.MvPolynomial.Monad

namespace RectangularH3.LowDeficit
open Module MvPolynomial RectangularH3.FiveCorePoles.Cotangent
open scoped BigOperators

variable {I K M J H : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
  [Fintype M] [Fintype J]

/-- Polynomial coordinates of the *one* scalar cell (i,k) in the actual
quotient record. The entire chart uses the basis relating physical
columns to the lifted scalar products. -/
noncomputable def higher_t0_obstruction_cells (B : Basis (M ⊕ J) ℂ (I → K → ℂ)) :
    (I × K) × H → MvPolynomial (J × H) ℂ :=
  fun ((i,k),h) => ∑ j,
    C (B.equivFun (thirdPureRow (Pi.single i 1) (Pi.single k 1)) (.inr j)) * X (j,h)

omit [Fintype I] in
theorem higher_t0_obstruction_cell_eval (B : Basis (M ⊕ J) ℂ (I → K → ℂ))
    (z : J × H → ℂ) (p : (I × K) × H) :
    eval z (higher_t0_obstruction_cells B p) =
      higher_t0_load_row B (fun j h => z (j,h)) p.1.1 (Pi.single p.1.2 1) p.2 := by
  classical
  rcases p with ⟨⟨i,k⟩,h⟩
  have he : LinearMap.single ℂ (fun _ : I => K → ℂ) i (Pi.single k 1) =
      thirdPureRow (Pi.single i 1) (Pi.single k 1) := by
    funext j l
    by_cases hij : j=i <;> simp [LinearMap.single_apply,thirdPureRow,Pi.single_apply,hij]
  change eval z (higher_t0_obstruction_cells B ((i,k),h)) =
    B.constr ℂ (Sum.elim (fun _ => (0 : H → ℂ)) (fun j h => z (j,h)))
      (LinearMap.single ℂ (fun _ : I => K → ℂ) i (Pi.single k 1)) h
  rw [he,Basis.constr_apply_fintype,Fintype.sum_sum_type]
  simp [higher_t0_obstruction_cells,Finset.sum_apply]

/-- An obstruction polynomial which is nonzero at an actual normalized
record remains nonzero after pulling back to the independent slot-load
coordinates. This is the exact scalar-record consumer of the dominant
slot prescription. No per-cross independent replacement is made. -/
theorem higher_t0_obstruction_pullback
    (B : Basis (M ⊕ J) ℂ (I → K → ℂ))
    (p : MvPolynomial ((I × K) × H) ℂ)
    (Q : (I → K → ℂ) →ₗ[ℂ] (H → ℂ))
    (hmark : ∀ m, Q (B (.inl m)) = 0)
    (hp : eval (fun x => Q (thirdPureRow (Pi.single x.1.1 1) (Pi.single x.1.2 1)) x.2) p ≠ 0) :
    bind₁ (higher_t0_obstruction_cells B) p ≠ 0 := by
  classical
  let z : J × H → ℂ := fun (j,h) => Q (B (.inr j)) h
  have hQ := (higher_t0_loads_exact_record B (fun j h => z (j,h))).2.2 Q hmark (fun _ => rfl)
  have hsame (x : (I × K) × H) : eval z (higher_t0_obstruction_cells B x) =
      Q (thirdPureRow (Pi.single x.1.1 1) (Pi.single x.1.2 1)) x.2 := by
    rw [higher_t0_obstruction_cell_eval]
    have he : higherRowSum (higher_t0_load_row B (fun j h => z (j,h)))
        (thirdPureRow (Pi.single x.1.1 1) (Pi.single x.1.2 1)) =
      higher_t0_load_row B (fun j h => z (j,h)) x.1.1 (Pi.single x.1.2 1) := by
      rw [higherRowSum_pure]
      simp [Pi.single_apply,ite_smul]
    rw [hQ] at he
    rw [← he]
  intro hh
  have hz : eval z (bind₁ (higher_t0_obstruction_cells B) p) =
      eval (fun x => Q (thirdPureRow (Pi.single x.1.1 1) (Pi.single x.1.2 1)) x.2) p := by
    change eval₂Hom (RingHom.id ℂ) z (bind₁ (higher_t0_obstruction_cells B) p) = _
    rw [eval₂Hom_bind₁]
    change eval (fun i => eval z (higher_t0_obstruction_cells B i)) p = _
    simp only [hsame]
  exact hp (by rw [←hz,hh,map_zero])

#print axioms higher_t0_obstruction_pullback
end RectangularH3.LowDeficit
