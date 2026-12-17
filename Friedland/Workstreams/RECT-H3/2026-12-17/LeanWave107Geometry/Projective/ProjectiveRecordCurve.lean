import ProjectiveCleared
import PaperArcNormalize87
/-! Exact polynomial arcs in an inverse-basis chart. The determinant
velocity is subtracted, not discarded. Denominators are allowed to exclude
all additional bad loci nonvanishing at the base point. -/
namespace RectangularH3.Projective
open Matrix Polynomial
noncomputable section
set_option linter.unusedSectionVars false

variable {K I W T V : Type*} [Field K] [Fintype I] [Fintype W] [Fintype V]
    [DecidableEq I] [DecidableEq W]

def mix (z : V → K) (A : V → Matrix I T K) : Matrix I T K := ∑ v,z v • A v

def mixedAction (p : ChartDirections K I W T V) (M : Matrix I I K) (z : V → K) :
    Matrix W T K :=
  let Q := p.selector*M
  (mix z p.frame * Q - Q * mix z p.owner * M + Q * mix z p.gauge) * p.domain

theorem mixed_action_entry (p : ChartDirections K I W T V) (M : Matrix I I K)
    (z : V → K) (w : W) (t : T) :
    mixedAction p M z w t = (actualMatrix p M *ᵥ z) (w,t) := by
  have he : mixedAction p M z = mix z (actualDirection p M) := by
    simp only [mixedAction,mix,actualDirection,Matrix.sum_mul,Matrix.mul_sum,
      Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Matrix.add_mul,Matrix.sub_mul]
  rw [he]
  simp [mix,Matrix.sum_apply,actualMatrix,Matrix.mulVec_apply_eq_sum,mul_comm]

def lineAtOne (A : Matrix I I K) : Matrix I I K[X] :=
  of fun i j => C ((1 : Matrix I I K) i j) + C (A i j)*X

def atParam (A : Matrix I T K[X]) (t : K) : Matrix I T K := A.map (evalRingHom t)

theorem atParam_line (A : Matrix I I K) (t : K) :
    atParam (lineAtOne A) t = 1 + t • A := by
  ext i j
  simp [atParam,lineAtOne]
  rw [mul_comm]

theorem eval_det (A : Matrix I I K[X]) (t : K) :
    A.det.eval t = (atParam A t).det :=
  RingHom.map_det (evalRingHom t) _

theorem coeff0_eval (A : Matrix I T K[X]) :
    pCoeff 0 A = atParam A 0 := by
  ext i j
  simp [pCoeff,atParam,coeff_zero_eq_eval_zero]

theorem coeff0_line (A : Matrix I I K) :
    pCoeff 0 (lineAtOne A) = 1 := by
  rw [coeff0_eval,atParam_line,zero_smul,add_zero]

theorem coeff1_line (A : Matrix I I K) :
    pCoeff 1 (lineAtOne A) = A := by
  ext i j
  simp [pCoeff,lineAtOne]

def recordN (p : ChartDirections K I W T V) (B : Matrix I I K[X]) (z : V → K) :
    Matrix W T K[X] :=
  lineAtOne (mix z p.frame) * quotientNumerator (p.selector.map C) B *
    lineAtOne (mix z p.gauge) * p.domain.map C

theorem atParam_mul (A : Matrix W I K[X]) (B : Matrix I T K[X]) (t : K) :
    atParam (A*B) t = atParam A t * atParam B t := by
  unfold atParam
  rw [Matrix.map_mul]

theorem atParam_const (P : Matrix I T K) (t : K) : atParam (P.map C) t = P := by
  ext x y
  simp [atParam]

theorem atParam_adj (B : Matrix I I K[X]) (t : K) :
    atParam B.adjugate t = (atParam B t).adjugate :=
  RingHom.map_adjugate (evalRingHom t) _

theorem eval_recordN (p : ChartDirections K I W T V) (B : Matrix I I K[X])
    (z : V → K) (t : K) :
    atParam (recordN p B z) t =
      (1 + t • mix z p.frame) * quotientNumerator p.selector (atParam B t) *
        (1 + t • mix z p.gauge) * p.domain := by
  unfold recordN quotientNumerator
  rw [atParam_mul,atParam_mul,atParam_mul,atParam_mul,atParam_line,atParam_line,
    atParam_const,atParam_const,atParam_adj]

theorem recordN_zero (p : ChartDirections K I W T V) (B : Matrix I I K[X])
    (M : Matrix I I K) (z : V → K) (hM : pCoeff 0 B * M = 1) :
    pCoeff 0 (recordN p B z) = B.det.eval 0 • (p.selector*M*p.domain) := by
  rw [coeff0_eval,eval_recordN,zero_smul,add_zero,Matrix.one_mul,zero_smul,add_zero,
    Matrix.mul_one,← coeff0_eval,numerator_spec _ _ _ hM,Matrix.smul_mul,
    coeff0_eval,eval_det]

theorem recordN_one (p : ChartDirections K I W T V) (B : Matrix I I K[X])
    (M : Matrix I I K) (z : V → K) (hM : pCoeff 0 B * M = 1)
    (hB : pCoeff 1 B = mix z p.owner) :
    pCoeff 1 (recordN p B z) = B.det.coeff 1 • (p.selector*M*p.domain) +
      B.det.eval 0 • mixedAction p M z := by
  let Q := p.selector*M
  have hn : pCoeff 0 (quotientNumerator (p.selector.map C) B) = B.det.eval 0 • Q := by
    rw [coeff0_eval,eval_det]
    have hh : B.adjugate.map (evalRingHom 0) = (atParam B 0).adjugate :=
      RingHom.map_adjugate (evalRingHom (0:K)) _
    have hc : (p.selector.map C).map (evalRingHom 0) = p.selector := by
      ext i j
      simp
    unfold atParam quotientNumerator
    rw [Matrix.map_mul,hc,hh]
    exact numerator_spec p.selector (atParam B 0) M (by rwa [← coeff0_eval])
  have hc0 : pCoeff 0 (p.domain.map C) = p.domain := by ext i j; simp [pCoeff]
  have hc1 : pCoeff 1 (p.domain.map C) = 0 := by ext i j; simp [pCoeff]
  have h1 := numerator_derivative p.selector B M hM
  rw [hn,hB] at h1
  simp only [recordN,pCoeff_mul_one,pCoeff_mul_zero,coeff0_line,coeff1_line,
    hc0,hc1,h1,hn,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,add_zero]
  dsimp only [mixedAction,Q]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.sub_mul,smul_add,smul_sub]
  simp only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

theorem derivative_at_origin (f : K[X]) : f.derivative.eval 0 = f.coeff 1 := by
  rw [← coeff_zero_eq_eval_zero,coeff_derivative]
  simp

/-- Only t for which the entire (finite) chart gate remains valid is
required; the derivative is that of the actual fraction N(t)/d(t). -/
theorem regular_fraction_separates [Infinite K] {S : Set (I → K)} {b : I → K}
    (arcs : ∀ v : I → K, ∃ (N : I → K[X]) (d g : K[X]),
      d.eval 0 ≠ 0 ∧ g.eval 0 ≠ 0 ∧
      (∀ i, (N i).eval 0 = d.eval 0 * b i) ∧
      (∀ i, (N i).coeff 1 = d.coeff 1 * b i + d.eval 0 * v i) ∧
      ∀ t, d.eval t ≠ 0 → g.eval t ≠ 0 → (fun i => (N i).eval t / d.eval t) ∈ S)
    (f : MvPolynomial I K) (hf : f ≠ 0) : ∃ y ∈ S, MvPolynomial.eval y f ≠ 0 := by
  apply PaperDominance57.separates (b:=b) _ f hf
  apply Paper.regular_arcs_directions87
  intro v
  obtain ⟨N,d,g,hd,hg,h0,h1,h⟩ := arcs v
  refine ⟨fun i => (N i-d*C (b i))*g,d*g,by simp [hd,hg],?_,?_,?_⟩
  · intro i
    simp [h0]
  · intro i
    simp only [derivative_mul,derivative_sub,derivative_C,mul_zero,add_zero,eval_add,
      eval_mul,eval_sub,eval_C,derivative_at_origin,h0,h1,sub_self,zero_mul]
    field_simp
    ring
  · intro t ht
    rw [eval_mul,mul_ne_zero_iff] at ht
    have he : (fun i => ((N i-d*C (b i))*g).eval t / (d*g).eval t + b i) =
        (fun i => (N i).eval t / d.eval t) := by
      funext i
      simp only [eval_mul,eval_sub,eval_C]
      field_simp [ht.1,ht.2]
      ring
    rw [he]
    exact h t ht.1 ht.2

#print axioms recordN_one
#print axioms regular_fraction_separates
end
end RectangularH3.Projective
