import HigherActualT0ObstructionHitRelink1300

namespace RectangularH3.LowDeficit
open Module MvPolynomial Matrix RectangularH3.FiveCorePoles.Cotangent

variable {I J H : Type*} [Fintype H] [DecidableEq H]
variable {d : ℕ}

/-- The two-mark quotient minor, with precisely one indeterminate per
coordinate of each physical scalar cell. -/
noncomputable def higherProjectedCellDet
    (L : (H → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (pick : Fin d → I × J) :
    MvPolynomial ((I × J) × H) ℂ :=
  (Matrix.of fun (i k : Fin d) =>
    ∑ t : H, MvPolynomial.C (L (Pi.single t 1) i) * X (pick k,t)).det

private theorem projected_cell_coordinate
    (L : (H → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (v : H → ℂ) (i : Fin d) :
    ∑ t : H, L (Pi.single t 1) i * v t = L v i := by
  classical
  have hs : (∑ t : H, v t • Pi.single t (1:ℂ)) = v := by
    funext t
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  calc
    _ = L (∑ t : H, v t • Pi.single t (1:ℂ)) i := by
      simp [map_sum,map_smul,Finset.sum_apply,mul_comm]
    _ = _ := by rw [hs]

theorem higher_projected_cell_det_eval
    (L : (H → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (pick : Fin d → I × J)
    (v : (I × J) × H → ℂ) :
    eval v (higherProjectedCellDet L pick) =
      (Matrix.of fun (i k : Fin d) => L (fun t => v (pick k,t)) i).det := by
  classical
  unfold higherProjectedCellDet
  rw [(eval v).map_det]
  congr 1
  ext i k
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,map_sum,map_mul,eval_C,eval_X]
  exact projected_cell_coordinate L (fun t => v (pick k,t)) i

/-- A fixed quotient coordinate map of arbitrary rank has a nonzero
minor on distinct scalar cells. Its comparison record vanishes on all
already fixed marked scalar products, not merely on two local marks. -/
theorem higher_projected_cell_comparison
    [DecidableEq I] [DecidableEq J]
    (L : (H → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (hL : Function.Surjective L)
    (pick : Fin d ↪ I × J) {M : Type*}
    (mark : M → I → J → ℂ)
    (hm : ∀ m k, mark m (pick k).1 (pick k).2 = 0) :
    ∃ Q : (I → J → ℂ) →ₗ[ℂ] (H → ℂ),
      (∀ m, Q (mark m) = 0) ∧
      eval (fun x => Q (thirdPureRow (Pi.single x.1.1 1) (Pi.single x.1.2 1)) x.2)
        (higherProjectedCellDet L pick) ≠ 0 := by
  classical
  choose lift hl using fun k : Fin d => hL (Pi.single k 1)
  let read : (I → J → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun x k => x (pick k).1 (pick k).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Q := (Fintype.linearCombination ℂ lift).comp read
  have hread (k : Fin d) :
      read (thirdPureRow (Pi.single (pick k).1 1) (Pi.single (pick k).2 1)) =
        Pi.single k 1 := by
    funext i
    change (Pi.single (pick k).1 (1:ℂ) : I → ℂ) (pick i).1 *
      (Pi.single (pick k).2 (1:ℂ) : J → ℂ) (pick i).2 = (Pi.single k (1:ℂ) : Fin d → ℂ) i
    by_cases e : i = k
    · subst i
      simp
    · by_cases a : (pick i).1 = (pick k).1
      · have b : (pick i).2 ≠ (pick k).2 := fun b => e (pick.injective (Prod.ext a b))
        simp [e,a,b]
      · simp [e,a]
  have hQ (k : Fin d) :
      L (Q (thirdPureRow (Pi.single (pick k).1 1) (Pi.single (pick k).2 1))) =
        Pi.single k 1 := by
    change L (Fintype.linearCombination ℂ lift
      (read (thirdPureRow (Pi.single (pick k).1 1) (Pi.single (pick k).2 1)))) = _
    rw [hread,Fintype.linearCombination_apply_single,one_smul,hl]
  refine ⟨Q, ?_, ?_⟩
  · intro m
    have hr : read (mark m) = 0 := funext (hm m)
    change Fintype.linearCombination ℂ lift (read (mark m)) = 0
    rw [hr,map_zero]
  · rw [higher_projected_cell_det_eval]
    have hid : (Matrix.of fun (i k : Fin d) => L
        (fun t => Q (thirdPureRow (Pi.single (pick k).1 1) (Pi.single (pick k).2 1)) t) i) = 1 := by
      ext i k
      change L (Q (thirdPureRow (Pi.single (pick k).1 1) (Pi.single (pick k).2 1))) i =
        (1 : Matrix (Fin d) (Fin d) ℂ) i k
      rw [hQ]
      by_cases e : i = k
      · subst i
        simp
      · rw [Matrix.one_apply_ne e]
        simp [e]
    rw [hid,Matrix.det_one]
    exact one_ne_zero

#print axioms higher_projected_cell_det_eval
#print axioms higher_projected_cell_comparison
end RectangularH3.LowDeficit
