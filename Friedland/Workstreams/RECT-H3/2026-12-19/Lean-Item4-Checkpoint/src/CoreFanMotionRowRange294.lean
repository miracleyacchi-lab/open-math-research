import CoreFanMotionThird292

/-! At full-row-rank Gale and maximal actual kernel rank, every allowed
support row is already in the actual base operator range. -/
namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J : Type*} [Field K] [Infinite K] [Fintype I] [Fintype J]

theorem affine_kernel_velocity294 (A E : Matrix I J K) (f : Matrix J Unit K)
    (q : K[X]) (hq : q.eval 0≠0)
    (hmax : ∀ t : K, q.eval t≠0 → (A+t • E).rank≤A.rank)
    (hf : A*f=0) : ∃ g : Matrix J Unit K, E*f+A*g=0 := by
  classical
  let F := affineLine A E
  have h0 : atParam F 0=A := by simp [F, atParam_line']
  have h1 : pCoeff 1 F=E := by
    ext i j
    simp [F,affineLine,pCoeff,smul_eq_mul]
  have hmax' (t : K) (ht : q.eval t≠0) : (atParam F t).rank≤(atParam F 0).rank := by
    rw [h0, show atParam F t=A+t • E from atParam_line' A E t]
    exact hmax t ht
  obtain ⟨P,d,hd,hP⟩ := polynomial_true_kernel_frameOn143 F q hq hmax'
  have hf0 : f.col ()∈LinearMap.ker (atParam F 0).mulVecLin := by
    rw [h0,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    change (A*f).col ()=0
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
  rw [pCoeff_mul_one,coeff_zero_matrix132 F,coeff_zero_matrix132 N,h0,hn0,h1] at h
  convert h using 1
  ext i j
  simp [pCoeff]

variable {H R V : Type*} {C : R → Type*} [Fintype H] [Fintype R] [Fintype V]
  [∀ i, Fintype (C i)]

theorem coefficient_velocity_exists294 (B : (i : R) → C i → V → K)
    (Γ Δ : Matrix H R K) (f : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank=Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank=Fintype.card H →
      (fixedPairGale B Λ).rank≤(fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ*f=0) :
    ∃ g : Matrix ((i : R) × C i) Unit K,
      fixedPairGale B Δ*f+fixedPairGale B Γ*g=0 := by
  obtain ⟨q,hq,hlo⟩ := rank_lower_on_pivot291 Γ Δ
  apply affine_kernel_velocity294 _ _ f q hq _ hf
  intro t ht
  rw [← fixedPairGale_line]
  exact hmax _ ((rank_le_card_height _).antisymm (hΓ ▸ hlo t ht))

theorem support_rows_in_gale_range294
    (B : (i : R) → C i → V → K)
    (Γ : Matrix H R K) (f : Matrix ((i : R) × C i) Unit K)
    (hΓ : Γ.rank=Fintype.card H)
    (hmax : ∀ Λ : Matrix H R K, Λ.rank=Fintype.card H →
      (fixedPairGale B Λ).rank≤(fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ*f=0)
    (v : H × V → K) (hv : ∀ h, (fun x => v (h,x))∈Support131 B f) :
    v ∈ LinearMap.range (fixedPairGale B Γ).mulVecLin := by
  let U : Matrix (H × V) Unit K := Matrix.of fun j _ => v j
  obtain ⟨Δ,hΔ⟩ := (row_support_iff131 B f U).mpr hv
  obtain ⟨g,hg⟩ := coefficient_velocity_exists294 B Γ Δ f hΓ hmax hf
  have hm : fixedPairGale B Γ*(-g)=U := by
    rw [Matrix.mul_neg]
    exact (eq_neg_iff_add_eq_zero.mpr (hΔ ▸ hg)).symm
  exact ⟨(-g).col (), congrArg (fun M : Matrix (H × V) Unit K => M.col ()) hm⟩

#print axioms affine_kernel_velocity294
#print axioms support_rows_in_gale_range294
end
end RectangularH3.Projective.MotionLift
