import HigherT0FixedCoreSlotHit0925Relink1300

namespace RectangularH3.LowDeficit
open Module MvPolynomial Matrix RectangularH3.FiveCorePoles.Cotangent

private theorem t0_row_basis_eval {B H : ℕ}
    (f : (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ)) (v : Fin B → ℂ) (i : Fin H) :
    ∑ k, f (Pi.single k 1) i * v k = f v i := by
  classical
  have hs : (∑ k, v k • Pi.single k (1:ℂ)) = v := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  calc
    _ = f (∑ k, v k • Pi.single k (1:ℂ)) i := by
      simp [map_sum,map_smul,Finset.sum_apply,mul_comm]
    _ = _ := by rw [hs]

theorem higher_t0_slot_lead_exact {I : Type*} {B H h : ℕ}
    (actual : I → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ))
    (own : Fin h → I) (l : Fin h) (v : Fin B → ℂ) :
    (higherT0PhysicalSlotLead actual own).submatrix id (fun k => (l,k)) *ᵥ v =
      actual (own l) v := by
  funext i
  exact t0_row_basis_eval (actual (own l)) v i

/-- The load on a scalar basis element is exactly the original base-row
correction against the chosen owner slots, in the same quotient. -/
theorem higher_t0_slot_load_exact {G I K M : Type*}
    [Fintype I] [DecidableEq I] {m : G → ℕ} {B H h : ℕ}
    (actual : I → (Fin B → ℂ) →ₗ[ℂ] (Fin H → ℂ))
    (own : Fin h → I) (base : (Σ s, Fin (m s)) → I → ℂ)
    (bs : Basis (M ⊕ (Σ s, Fin (m s))) ℂ (I → K → ℂ))
    (scale : ℂ) (z : higherReserveVariable G m B h → ℂ)
    (j : Σ s, Fin (m s)) :
    let F := higherT0PhysicalSlotLead actual own
    let A := fun r => higherT0PhysicalSlotOffset (h:=h) actual (base r)
    let v := fun l : Fin h => (higherReserveSlotValue z j.1).col (j.2,l)
    let C := higher_t0_load_row bs
      (fun j k => eval z (slotPrescriptionPolynomial (fun r => scale • F + A r) (j,k)))
    higherRowSum C (bs (.inr j)) =
      ∑ l, (scale • actual (own l) (v l) + ∑ i, base j i • actual i (v l)) := by
  classical
  dsimp only
  rw [(higher_t0_loads_exact_record bs _).2.1 j]
  funext i
  simp only [slotPrescriptionPolynomial,map_sum,map_mul,eval_C,eval_X,Fintype.sum_prod_type,
    Matrix.add_apply,Matrix.smul_apply,higherT0PhysicalSlotLead,higherT0PhysicalSlotOffset,
    Matrix.of_apply,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  simp only [add_mul,Finset.sum_add_distrib]
  congr 1
  · simp_rw [mul_assoc,← Finset.mul_sum]
    congr 1
    exact t0_row_basis_eval (actual (own l)) ((higherReserveSlotValue z j.1).col (j.2,l)) i
  · simp_rw [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.mul_sum]
    congr 1
    exact t0_row_basis_eval (actual x) ((higherReserveSlotValue z j.1).col (j.2,l)) i

#print axioms higher_t0_slot_lead_exact
#print axioms higher_t0_slot_load_exact
end RectangularH3.LowDeficit
