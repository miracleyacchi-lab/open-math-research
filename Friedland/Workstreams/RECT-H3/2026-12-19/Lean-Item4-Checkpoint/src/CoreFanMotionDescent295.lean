import CoreFanMotionReadout293

/-! Literal Grassmannian descent follows by differentiating a true
continuation of every relation in a maximal-rank word chart. -/
namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J : Type*} [Field K] [Infinite K] [Fintype I] [Fintype J]

theorem polynomial_kernel_velocity295 (F : Matrix I J K[X]) (f : Matrix J Unit K)
    (q : K[X]) (hq : q.eval 0≠0)
    (hmax : ∀ t : K, q.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (hf : atParam F 0*f=0) : ∃ g : Matrix J Unit K, pCoeff 1 F*f+atParam F 0*g=0 := by
  classical
  obtain ⟨P,d,hd,hP⟩ := polynomial_true_kernel_frameOn143 F q hq hmax
  have hf0 : f.col ()∈LinearMap.ker (atParam F 0).mulVecLin := by
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
    change (atParam F 0*f).col ()=0
    rw [hf]
    rfl
  obtain ⟨u,hu⟩ := (hP 0 hd).2 ▸ hf0
  let U : Matrix J Unit K := Matrix.of fun j _ => u j
  let N := P*U.map Polynomial.C
  have heval (t : K) : atParam N t=atParam P t*U := by simp [N,atParam_mul,atParam_const]
  have hcol (t : K) : (atParam N t).col ()=(atParam P t).mulVecLin u := by
    rw [heval]
    rfl
  have hn0 : atParam N 0=f := by
    ext j z
    cases z
    exact congrFun ((hcol 0).trans hu) j
  have hpoly : F*N=0 := by
    apply Matrix.ext
    intro i j
    cases j
    have hd' : d≠0 := by intro hz; simp [hz] at hd
    change (F*N) i ()=0
    apply (mul_eq_zero.mp ?_).resolve_right hd'
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_zero]
    by_cases ht : d.eval t=0
    · rw [ht,mul_zero]
    · have hz : (atParam N t).col ()∈LinearMap.ker (atParam F t).mulVecLin := by
        rw [hcol,← (hP t ht).2]
        exact LinearMap.mem_range_self _ _
      have hh := LinearMap.mem_ker.mp hz
      change ((atParam F t)*(atParam N t)).col ()=0 at hh
      rw [← atParam_mul] at hh
      have hw : ((F*N) i ()).eval t=0 := congrFun hh i
      rw [hw,zero_mul]
  refine ⟨pCoeff 1 N,?_⟩
  have h := congrArg (pCoeff 1) hpoly
  rw [pCoeff_mul_one,coeff_zero_matrix132 F,coeff_zero_matrix132 N,hn0] at h
  convert h using 1
  ext i j
  simp [pCoeff]


theorem polynomial_first_coeff_relation295 (F : Matrix I J K[X]) (q : K[X])
    (hq : q.eval 0≠0)
    (hmax : ∀ t : K, q.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank) :
    LinearMap.ker (atParam F 0).mulVecLin ≤
      (LinearMap.range (atParam F 0).mulVecLin).comap (pCoeff 1 F).mulVecLin := by
  intro f hf
  let A : Matrix J Unit K := Matrix.of fun j _ => f j
  have ha : atParam F 0*A=0 := by
    ext i j
    cases j
    exact congrFun (LinearMap.mem_ker.mp hf) i
  obtain ⟨g,hg⟩ := polynomial_kernel_velocity295 F A q hq hmax ha
  have hh : pCoeff 1 F*A = atParam F 0*(-g) := by
    rw [Matrix.mul_neg]
    exact eq_neg_iff_add_eq_zero.mpr hg
  exact ⟨(-g).col (), (congrArg (fun M : Matrix I Unit K => M.col ()) hh).symm⟩

#print axioms polynomial_first_coeff_relation295
end
end RectangularH3.Projective.MotionLift
