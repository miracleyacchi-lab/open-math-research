import CoreFanCommonLambda195
import CoreFanPrivateOpen195

/-! Actual CORE_FANS private-slot parametrization. The source factors
are exactly the per-cell, per-core-plane slots of the reserve embedding.
One λ serves all cells, and one source realizes both the prescribed
scalar open and the private-coordinate independence. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

theorem coreFan_joint_prescription195 {p s k T h B : ℕ} {Q : Type*}
    [Fintype Q] [DecidableEq Q] (mark : Fin k ↪ Fin p) (hT : k≤T)
    (cap : T*h≤B) (extra : ReserveCell192 mark ↪ Fin s × Fin (T-k))
    (Fcore : Fin h → Matrix Q (Fin B) ℂ)
    (Fbase : ReserveNonmark192 mark s → Matrix Q (Fin B) ℂ)
    (onto : Function.Surjective
      (Matrix.mulVec (Matrix.of (fun j (v : Fin h × Fin B) => Fcore v.1 j v.2))))
    (guard : MvPolynomial (ReserveNonmark192 mark s × Q) ℂ) (hg : guard ≠ 0) :
    ∃ l : ℂ, l ≠ 0 ∧
      ∃ y : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ,
      LinearIndependent ℂ (supportedPrivate195 (reservePrivate192 cap hT extra) y) ∧
      eval (fun q => ∑ v : Fin h × Fin B,
        (Fbase q.1 q.2 v.2+l*Fcore v.1 q.2 v.2)*y ((q.1,v.1),v.2)) guard ≠ 0 := by
  classical
  let A (q : ReserveNonmark192 mark s) : Matrix Q (Fin h × Fin B) ℂ :=
    fun j v => Fbase q j v.2
  let D : Matrix Q (Fin h × Fin B) ℂ := fun j v => Fcore v.1 j v.2
  obtain ⟨l,hl,honto⟩ := common_lambda_surjective195 A D onto
  let pol (q : ReserveNonmark192 mark s × Q) :
      MvPolynomial ((ReserveNonmark192 mark s × Fin h) × Fin B) ℂ :=
    ∑ v : Fin h × Fin B,
      C ((A q.1+l • D) q.2 v) * X ((q.1,v.1),v.2)
  have ev (y : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ)
      (q : ReserveNonmark192 mark s × Q) :
      eval y (pol q) = ((A q.1+l • D).mulVec (fun v => y ((q.1,v.1),v.2))) q.2 := by
    simp [pol,Matrix.mulVec,dotProduct]
  have ontoPol : Function.Surjective
      (fun y : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ => fun q => eval y (pol q)) := by
    intro target
    let v (q : ReserveNonmark192 mark s) := Classical.choose (honto q (fun j => target (q,j)))
    have hv (q : ReserveNonmark192 mark s) :
        (A q+l • D).mulVec (v q) = fun j => target (q,j) :=
      Classical.choose_spec (honto q (fun j => target (q,j)))
    let y : ((ReserveNonmark192 mark s × Fin h) × Fin B) → ℂ :=
      fun q => v q.1.1 (q.1.2,q.2)
    refine ⟨y,?_⟩
    funext q
    change eval y (pol q) = target q
    rw [ev]
    exact congrFun (hv q.1) q.2
  obtain ⟨y,hy,hh⟩ := core_private_prescriptions195 (reservePrivate192 cap hT extra) pol ontoPol guard hg
  refine ⟨l,hl,y,hy,?_⟩
  have he : (fun q => eval y (pol q)) = fun q => ∑ v : Fin h × Fin B,
      (Fbase q.1 q.2 v.2+l*Fcore v.1 q.2 v.2)*y ((q.1,v.1),v.2) := by
    funext q
    rw [ev]
    rfl
  rwa [he] at hh

#print axioms coreFan_joint_prescription195
end
end RectangularH3.FortyEight.SmallWide
