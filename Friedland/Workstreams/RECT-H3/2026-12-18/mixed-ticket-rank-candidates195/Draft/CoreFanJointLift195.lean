import CoreFanActualPrescriptions195
import CoreFanSpareExtension195

/-! Join the independent private slots, per-spare-row maps, and one
scalar map on the literal shear basis. This is the record construction
above an already supplied common core quotient, not its dominance. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

theorem coreFan_actual_scalar_lifts195 {p s k T h B : ℕ} {Q : Type*}
    [Fintype Q] [DecidableEq Q] (mark : Fin k ↪ Fin p) (hT : k≤T)
    (cap : T*h≤B) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (Fcore : Fin h → Matrix Q (Fin B) ℂ)
    (Fbase : ReserveNonmark192 mark s → Matrix Q (Fin B) ℂ)
    (onto : Function.Surjective
      ((fun j (v : Fin h × Fin B) => Fcore v.1 j v.2) : Matrix Q (Fin h × Fin B) ℂ).mulVec)
    (guard : MvPolynomial (ReserveNonmark192 mark s × Q) ℂ) (hg : guard ≠ 0) :
    ∃ λ : ℂ, λ ≠ 0 ∧
      ∃ y : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ,
      ∃ spare : Fin s → (Fin B → ℂ) →ₗ[ℂ] (Q → ℂ),
      ∃ L : ScalarCoeffs192 ℂ p s k →ₗ[ℂ] (Q → ℂ),
        let v (q : ReserveNonmark192 mark s) (i : Fin h) := fun b => y ((q,i),b)
        let row (q : ReserveNonmark192 mark s) := (reserveAddress192 hT extra q).1
        let value (q : ReserveNonmark192 mark s) :=
          ∑ i, ((Fbase q).mulVecLin+λ • (Fcore i).mulVecLin) (v q i)
        LinearIndependent ℂ (supportedPrivate195 (reservePrivate192 cap hT extra) y) ∧
        eval (fun q => value q.1 q.2) guard ≠ 0 ∧
        (∀ q i, spare (row q) (v q i)=λ • (Fcore i).mulVecLin (v q i)) ∧
        (∀ j l, L (Pi.single (.inr j,l) 1)=value (.inl (j,l))) ∧
        (∀ x : ReserveCell192 mark,
          L (Pi.single (baseCell192 mark x) 1+Pi.single (addedCell192 mark extra x) 1)=value (.inr x)) ∧
        ∀ l, L (Pi.single (.inl (mark l),l) 1)=0 := by
  classical
  obtain ⟨lam,hlam,y,hy,hg⟩ := coreFan_joint_prescription195 mark hT cap extra Fcore Fbase onto guard hg
  let v (q : ReserveNonmark192 mark s) (i : Fin h) := fun b => y ((q,i),b)
  let value (q : ReserveNonmark192 mark s) :=
    ∑ i, ((Fbase q).mulVecLin+lam • (Fcore i).mulVecLin) (v q i)
  let want (q : ReserveNonmark192 mark s × Fin h) :=
    lam • (Fcore q.2).mulVecLin (v q.1 q.2)
  obtain ⟨S,hS⟩ := spareMaps_prescribed195 (reservePrivate192 cap hT extra) y hy want
  obtain ⟨L,h1,h2,h3⟩ := scalarReservePrescription192 ℂ mark extra value
  have ev (q : ReserveNonmark192 mark s × Q) :
      value q.1 q.2 = ∑ v : Fin h × Fin B,
        (Fbase q.1 q.2 v.2+lam*Fcore v.1 q.2 v.2)*y ((q.1,v.1),v.2) := by
    dsimp [value,v]
    simp only [Finset.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Fintype.sum_prod_type,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  have hg' : eval (fun q => value q.1 q.2) guard ≠ 0 := by
    rw [funext ev]
    exact hg
  refine ⟨lam,hlam,y,S,L,hy,hg',?_,h1,h2,h3⟩
  intro q i
  have e := hS (q,i)
  rw [reservePrivate_row192] at e
  exact e

#print axioms coreFan_actual_scalar_lifts195
end
end RectangularH3.FortyEight.SmallWide
