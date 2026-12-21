import HigherActualT0ObstructionHit
import HigherActualSpareScalarJoin1552

namespace RectangularH3.LowDeficit
open Module Matrix MvPolynomial RectangularH3.FiveCorePoles.Cotangent

/-- The coefficients at the actual nonvanishing scalar specialization
are exactly the input loads of the original joined quotient. No extra
choice of scalar values or of spare-owner maps occurs in this readback. -/
theorem higher_actual_slot_load_eval1552
    {S I : Type*} [Fintype S] [Fintype I] {m : S → ℕ} {B E : ℕ}
    (F : I → (Fin B → ℂ) →ₗ[ℂ] (Fin E → ℂ))
    (own : Fin 3 → I) (base : (Σ s, Fin (m s)) → I → ℂ)
    (scale : ℂ) (z : higherReserveVariable S m B 3 → ℂ)
    (j : Σ s, Fin (m s)) (k : Fin E) :
    let L : Matrix (Fin E) (Fin 3 × Fin B) ℂ :=
      fun i t => F (own t.1) (Pi.single t.2 1) i
    let A : (Σ s, Fin (m s)) → Matrix (Fin E) (Fin 3 × Fin B) ℂ :=
      fun q i t => ∑ s, base q s • F s (Pi.single t.2 1) i
    let v : Fin 3 → Fin B → ℂ := fun l b => higherReserveSlotValue z j.1 b (j.2,l)
    eval z (slotPrescriptionPolynomial (fun q => scale • L + A q) (j,k)) =
      (∑ l, (scale • F (own l) (v l) + ∑ i, base j i • F i (v l))) k := by
  classical
  dsimp only
  have he (f : (Fin B → ℂ) →ₗ[ℂ] (Fin E → ℂ)) (l : Fin 3) :
      ∑ b, f (Pi.single b 1) k * z (j,(l,b)) = f (fun b => z (j,(l,b))) k := by
    let x : Fin B → ℂ := fun b => z (j,(l,b))
    have hx : ∑ b, x b • (Pi.single b (1:ℂ) : Fin B → ℂ) = x := by
      funext b
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have hh := congrArg (fun u => f u k) hx
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hh
    simpa only [x,mul_comm] using hh
  simp only [slotPrescriptionPolynomial,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,
    Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, higherReserveSlotValue,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  change (∑ b, (scale * F (own l) (Pi.single b 1) k +
      ∑ i, base j i * F i (Pi.single b 1) k) * z (j,(l,b))) =
    scale * F (own l) (fun b => z (j,(l,b))) k +
      ∑ i, base j i * F i (fun b => z (j,(l,b))) k
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,Finset.sum_mul]
  rw [he,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum,he]

#print axioms higher_actual_slot_load_eval1552
end RectangularH3.LowDeficit
