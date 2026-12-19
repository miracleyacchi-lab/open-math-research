import CoreFanFlagArcCompat355
import CoreFanNestedJetSplit589

namespace RectangularH3.FortyEight.SmallWide
open Matrix Filter
open scoped Topology
noncomputable section

private theorem det_entry_diff590 {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℂ → Matrix I I ℂ) (hA : ∀ i j, DifferentiableAt ℂ (fun t => A t i j) 0) :
    DifferentiableAt ℂ (fun t => (A t).det) 0 := by
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  apply DifferentiableAt.const_mul
  exact DifferentiableAt.fun_finsetProd (fun j _ => hA (σ j) j)

private theorem adj_entry_diff590 {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℂ → Matrix I I ℂ) (hA : ∀ i j, DifferentiableAt ℂ (fun t => A t i j) 0) (i j : I) :
    DifferentiableAt ℂ (fun t => (A t).adjugate i j) 0 := by
  simp_rw [Matrix.adjugate_apply]
  apply det_entry_diff590
  intro a b
  by_cases h : a=j
  · subst a
    simp_rw [Matrix.updateRow_self]
    exact differentiableAt_const ((Pi.single i (1:ℂ) : I → ℂ) b)
  · simpa only [Matrix.updateRow_ne h] using hA a b

/-- Differentiate genuine inclusion of the moving inner plane in the
outer one. The two frames may use arbitrary different gauges. The
adjugate clears the chart denominator; its derivative drops out of the
normal projection, since both base frames are killed by that projection. -/
theorem nested_relative_first590 {Q I J D : Type} [Fintype Q] [Fintype I]
    [DecidableEq I] [Fintype J]
    (F : ℂ → Matrix Q I ℂ) (H : ℂ → Matrix Q J ℂ)
    (dF : Matrix Q I ℂ) (dH : Matrix Q J ℂ)
    (L : Matrix I Q ℂ) (π : Matrix D Q ℂ) (B : Matrix I J ℂ)
    (hL : L*F 0=1) (hπ : π*F 0=0) (hB : H 0=F 0*B)
    (hInc : ∀ᶠ t in 𝓝 (0:ℂ), ∃ C : Matrix I J ℂ, H t=F t*C)
    (hF : ∀ i j, HasDerivAt (fun t => F t i j) (dF i j) 0)
    (hH : ∀ i j, HasDerivAt (fun t => H t i j) (dH i j) 0) :
    π*dH=(π*dF)*B := by
  let U (t : ℂ) := L*F t
  let A (t : ℂ) := (U t).adjugate
  let Y (t : ℂ) := L*H t
  let C (t : ℂ) := A t*Y t
  let D (t : ℂ) := (U t).det
  have hU₀ : U 0=1 := hL
  have hY₀ : Y 0=B := by
    change L*H 0=B
    rw [hB,← Matrix.mul_assoc,hL,Matrix.one_mul]
  have hC₀ : C 0=B := by simp [C,A,hU₀,hY₀]
  have hD₀ : D 0=1 := by simp [D,hU₀]
  have hD : DifferentiableAt ℂ D 0 := by
    apply det_entry_diff590 U
    intro i j
    exact (fan_matrix_entry_deriv355 (fun _ => L) F 0 dF
      (fun i j => hasDerivAt_const (0:ℂ) (L i j)) hF i j).differentiableAt
  have hC (i j) : DifferentiableAt ℂ (fun t => C t i j) 0 := by
    have ha (s t) : DifferentiableAt ℂ (fun x => A x s t) 0 := by
      apply adj_entry_diff590 U
      intro a b
      exact (fan_matrix_entry_deriv355 (fun _ => L) F 0 dF
        (fun i j => hasDerivAt_const (0:ℂ) (L i j)) hF a b).differentiableAt
    have hy (s t) : DifferentiableAt ℂ (fun x => Y x s t) 0 :=
      (fan_matrix_entry_deriv355 (fun _ => L) H 0 dH
        (fun i j => hasDerivAt_const (0:ℂ) (L i j)) hH s t).differentiableAt
    simp only [C,Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun l _ => (ha i l).fun_mul (hy l j)
  have hEq : ∀ᶠ t in 𝓝 (0:ℂ), D t • (π*H t)=(π*F t)*C t := by
    filter_upwards [hInc] with t ⟨W,hW⟩
    have hc : C t=D t • W := by
      change (U t).adjugate*(L*H t)=_
      rw [hW,← Matrix.mul_assoc L,show L*F t=U t from rfl,← Matrix.mul_assoc,
        Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
    rw [hc,hW,Matrix.mul_smul,Matrix.mul_assoc]
  have hπH : π*H 0=0 := by rw [hB,← Matrix.mul_assoc,hπ,Matrix.zero_mul]
  have hn (i j) : HasDerivAt (fun t => (π*H t) i j) ((π*dH) i j) 0 := by
    simpa only [Matrix.zero_mul,zero_add] using fan_matrix_entry_deriv355 (fun _ => π) H 0 dH
      (fun i j => hasDerivAt_const (0:ℂ) (π i j)) hH i j
  have hf (i j) : HasDerivAt (fun t => (π*F t) i j) ((π*dF) i j) 0 := by
    simpa only [Matrix.zero_mul,zero_add] using fan_matrix_entry_deriv355 (fun _ => π) F 0 dF
      (fun i j => hasDerivAt_const (0:ℂ) (π i j)) hF i j
  let dC : Matrix I J ℂ := fun i j => deriv (fun t => C t i j) 0
  apply Matrix.ext
  intro i j
  have ha := hD.hasDerivAt.fun_mul (hn i j)
  have hb := fan_matrix_entry_deriv355 (fun t => π*F t) C (π*dF) dC hf
    (fun i j => (hC i j).hasDerivAt) i j
  have hab : (fun t => D t * (π*H t) i j) =ᶠ[𝓝 (0:ℂ)] (fun t => ((π*F t)*C t) i j) :=
    hEq.mono (fun t ht => congrFun (congrFun ht i) j)
  have he := (ha.congr_of_eventuallyEq hab.symm).unique hb
  simpa only [hD₀,hπH,hπ,hC₀,Matrix.zero_apply,Matrix.zero_mul,mul_zero,one_mul,zero_add,add_zero] using he

#print axioms nested_relative_first590
end
end RectangularH3.FortyEight.SmallWide
