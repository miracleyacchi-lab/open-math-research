import CoreFanPhysicalGaugeJet370
import CoreFanFlagArcCompat355

/-! The inverse private basis arc is differentiable, with jet -B,
so transported contact-plane derivatives are genuine derivatives
of the same reparametrization. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix Filter
open scoped Topology Matrix BigOperators
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]

private theorem physical_det_diff384 (X : ℂ → Matrix B B ℂ)
    (hX : ∀ i j, DifferentiableAt ℂ (fun t => X t i j) 0) :
    DifferentiableAt ℂ (fun t => (X t).det) 0 := by
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  exact DifferentiableAt.fun_finsetProd (fun j _ => hX (σ j) j)

theorem physical_inverse_row_jet384 (A : Matrix B B ℂ) (i j : B) :
    HasDerivAt (fun t : ℂ => ((1+t • A : Matrix B B ℂ)⁻¹) i j) (-(A i j)) 0 := by
  let M (t : ℂ) : Matrix B B ℂ := 1+t • A
  have hd (i j : B) : HasDerivAt (fun t => M t i j) (A i j) 0 := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply,smul_eq_mul]
    simpa only [one_mul] using
      (((hasDerivAt_id' (0:ℂ)).mul_const (A i j)).const_add ((1 : Matrix B B ℂ) i j))
  have hDet := physical_det_diff384 M (fun i j => (hd i j).differentiableAt)
  have h0 : M 0 = 1 := by simp [M]
  have hDet0 : (M 0).det ≠ 0 := by simp [h0]
  have hReg : ∀ᶠ t : ℂ in 𝓝 0, (M t).det ≠ 0 := hDet.continuousAt.eventually_ne hDet0
  let N (t : ℂ) : Matrix B B ℂ := (M t)⁻¹
  have hN0 : N 0 = 1 := by simp [N,h0]
  have hDiff (i j : B) : DifferentiableAt ℂ (fun t => N t i j) 0 := by
    simp only [N,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    apply DifferentiableAt.mul (hDet.inv hDet0)
    simp_rw [Matrix.adjugate_apply]
    apply physical_det_diff384
    intro a b
    by_cases hj : a=j
    · subst a
      simp_rw [Matrix.updateRow_self]
      exact differentiableAt_const ((Pi.single i (1:ℂ) : B → ℂ) b)
    · simpa only [Matrix.updateRow_ne hj] using (hd a b).differentiableAt
  let dN : Matrix B B ℂ := fun i j => deriv (fun t => N t i j) 0
  have hdN (i j : B) : HasDerivAt (fun t => N t i j) (dN i j) 0 :=
    (hDiff i j).hasDerivAt
  have hProd : ∀ᶠ t : ℂ in 𝓝 0, N t * M t = 1 :=
    hReg.mono fun t ht => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)
  have hSum : dN+A=0 := by
    ext i j
    have hp := fan_matrix_entry_deriv355 N M dN A hdN hd i j
    have hz : (fun t => (N t * M t) i j) =ᶠ[𝓝 (0:ℂ)] fun _ => (1 : Matrix B B ℂ) i j :=
      hProd.mono fun t ht => congrFun (congrFun ht i) j
    simpa only [h0,hN0,Matrix.mul_one,Matrix.one_mul,Matrix.zero_apply] using
      hp.unique ((hasDerivAt_const (0:ℂ) ((1 : Matrix B B ℂ) i j)).congr_of_eventuallyEq hz)
  have hN : dN = -A := eq_neg_of_add_eq_zero_left hSum
  simpa only [hN,Matrix.neg_apply] using hdN i j

#print axioms physical_inverse_row_jet384
end
end RectangularH3.FortyEight.SmallWide
