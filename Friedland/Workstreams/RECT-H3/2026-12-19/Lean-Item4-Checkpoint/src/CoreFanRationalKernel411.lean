import CoreFanRationalMatrix410
import CoreFanMotionLift286
import CoreFanContactLinearJet405

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap MvPolynomial RectangularH3.Projective
noncomputable section
variable {I J σ : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Sections and their common linear normal jet on the *actual rational*
Gram chart, with a single matrix denominator, not a polynomial
substitution that moves the base or alters the readout. -/
theorem rational_kernel_jet411
    (A : Matrix I J (MvPolynomial σ ℂ)) (x : ℂ → σ → ℂ)
    (p q : σ → Polynomial ℂ) (e : Polynomial ℂ) (he : e.eval 0≠0)
    (hQ : ∀ i, (q i).eval 0≠0)
    (hCoord : ∀ t, e.eval t≠0 → ∀ i, (q i).eval t*x t i=(p i).eval t)
    (hRank : ∀ t, e.eval t≠0 →
      (A.map (eval (x t))).rank≤(A.map (eval (x 0))).rank) :
    let Z := ker (A.map (eval (x 0))).mulVecLin
    ∃ (N : Matrix I J (Polynomial ℂ)) (e' : Polynomial ℂ)
      (d : Z →ₗ[ℂ] ((J → ℂ) ⧸ Z)),
      e'.eval 0≠0 ∧
      (∀ t, e'.eval t≠0 →
        ker ((atParam N t).mulVecLin)=ker ((A.map (eval (x t))).mulVecLin)) ∧
      (∀ z : Z, ∃ V : Matrix J Unit (Polynomial ℂ),
        (atParam V 0).col ()=z.val ∧ N*V=0) ∧
      (∀ (z : Z) (V : Matrix J Unit (Polynomial ℂ)),
        (atParam V 0).col ()=z.val → N*V=0 →
        d z=Z.mkQ ((pCoeff 1 V).col ())) := by
  dsimp only
  classical
  let Z := ker (A.map (eval (x 0))).mulVecLin
  obtain ⟨N,D,hD,hEq⟩ := rational_matrix_numerator410 A x p q e he hQ hCoord
  let g := e*D
  have hg : g.eval 0≠0 := by simp [g,he,hD]
  have hb : ∀ t, g.eval t≠0 → atParam N t=(D.eval t) • A.map (eval (x t)) := hEq
  have hK t (ht : g.eval t≠0) :
      ker ((atParam N t).mulVecLin)=ker ((A.map (eval (x t))).mulVecLin) := by
    have hD' : D.eval t≠0 := right_ne_zero_of_mul (by simpa [g,Polynomial.eval_mul] using ht)
    rw [hb t ht]
    ext z
    simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.smul_mulVec]
    exact smul_eq_zero_iff_right hD' 
  have hRank' t (ht : g.eval t≠0) : (atParam N t).rank≤(atParam N 0).rank := by
    have hz : e.eval t≠0 := left_ne_zero_of_mul (by simpa [g,Polynomial.eval_mul] using ht)
    have hD' : D.eval t≠0 := right_ne_zero_of_mul (by simpa [g,Polynomial.eval_mul] using ht)
    rw [hb t ht,hb 0 hg,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hD'),
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hD)]
    exact hRank t hz
  obtain ⟨Q,l,hl,hFrame⟩ := RectangularH3.Projective.MotionLift.polynomial_true_kernel_frameOn143 N g hg hRank'
  have hExtend : ∀ z ∈ ker (atParam N 0).mulVecLin, ∃ V : Matrix J Unit (Polynomial ℂ),
      (atParam V 0).col ()=z ∧ N*V=0 := by
    intro z hz
    obtain ⟨y,hy⟩ := (hFrame 0 hl).2 ▸ hz
    let Y : Matrix J Unit ℂ := fun j _ => y j
    let V := Q * Y.map Polynomial.C
    have hv (t : ℂ) : (atParam V t).col ()=(atParam Q t).mulVecLin y := by
      rw [show V=Q*Y.map Polynomial.C from rfl,atParam_mul,atParam_const]
      rfl
    refine ⟨V,by rwa [hv],?_⟩
    apply Matrix.ext
    intro i j
    cases j
    have hp (t : ℂ) (ht : l.eval t≠0) : (atParam (N*V) t) i ()=0 := by
      have h := LinearMap.mem_range_self (atParam Q t).mulVecLin y
      have hF : range (atParam Q t).mulVecLin=ker (atParam N t).mulVecLin := (hFrame t ht).2
      rw [hF,← hv] at h
      rw [atParam_mul]
      exact congrFun (LinearMap.mem_ker.mp h) i
    have hl' : l≠0 := fun h => hl (by rw [h,Polynomial.eval_zero])
    apply (mul_eq_zero.mp ?_).resolve_right hl'
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_zero]
    by_cases ht : l.eval t=0
    · rw [ht,mul_zero]
    · change (atParam (N*V) t) i () * l.eval t = 0
      rw [hp t ht,zero_mul]
  have h0 := hK 0 hg
  have H := contact_kernel_linear_jet405 N hExtend
  dsimp only at H
  rw [h0] at H
  obtain ⟨d,hd⟩ := H
  refine ⟨N,g,d,hg,hK,?_ ,hd⟩
  intro z
  exact hExtend z.val (h0.symm ▸ z.property)

#print axioms rational_kernel_jet411
end
end RectangularH3.FortyEight.SmallWide
