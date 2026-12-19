import CoreFanMotionWordFrame319

namespace RectangularH3.Projective.MotionLift
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K H W V : Type*} [Field K] [Fintype H] [DecidableEq H] [Fintype W]
  [DecidableEq W] [Fintype V] {C : H ⊕ W → Type*} [∀ i, Fintype (C i)]

/-- The admissible fixed-pair direction determines rational third marks
and a rational full conormal with one physical word, without requiring
the chosen coefficient variation to preserve the normalized pivot. -/
theorem actual_fixed_pair_physical_arc320
    (B : (i : H ⊕ W) → C i → V → K)
    (Γ : Matrix H (H ⊕ W) K) (f g : Matrix ((i : H ⊕ W) × C i) Unit K)
    (hPivot : Γ.submatrix _root_.id Sum.inl=1)
    (hΓ : Γ.rank=Fintype.card H)
    (hMax : ∀ Λ : Matrix H (H ⊕ W) K, Λ.rank=Fintype.card H →
      (fixedPairGale B Λ).rank≤(fixedPairGale B Γ).rank)
    (hf : fixedPairGale B Γ*f=0)
    (hg : ∀ h, (fun v => (fixedPairGale B Γ*g) (h,v) ()) ∈ Support131 B f) :
    ∃ (d e q : K[X]) (R : Matrix W (H ⊕ W) K[X]) (T : Matrix V W K[X])
      (N : Matrix ((i : H ⊕ W) × C i) Unit K[X]),
      d.eval 0=1 ∧ e.eval 0=1 ∧ q.eval 0≠0 ∧ atParam N 0=f ∧
      pCoeff 1 N=d.coeff 1 • f+g ∧
      atParam T 0 = (pairValues B f).submatrix _root_.id Sum.inr ∧
      atParam R 0 * Matrix.fromBlocks (1 : Matrix H H K) 0
        (Γ.submatrix _root_.id Sum.inr).transpose 1 =
        (Matrix.of fun i j => match j with
          | .inl _ => 0 | .inr k => (1 : Matrix W W K) i k) ∧
      ∀ t : K, q.eval t≠0 → d.eval t≠0 ∧ e.eval t≠0 ∧
        let F := pairValues B ((d.eval t)⁻¹ • atParam N t)
        let Z := (e.eval t)⁻¹ • atParam R t
        let C' := (d.eval t)⁻¹ • atParam T t
        C'*Z=F ∧ C'=F.submatrix _root_.id Sum.inr := by
  obtain ⟨Δ,hΔ⟩ := (word_velocity_iff131 B Γ f g).mpr hg
  obtain ⟨N,d,p,hd,hp,hN0c,hN1,hPath⟩ := actual_fixed_pair_gale_arc B Γ Δ f g
    hΓ (fun t ht => hMax (Γ+t • Δ) ht) hf hΔ
  let U := affineLine Γ Δ
  let A : Matrix H H K[X] := U.submatrix _root_.id Sum.inl
  let G : Matrix H W K[X] := U.submatrix _root_.id Sum.inr
  have hA (t : K) : atParam A t=(Γ+t • Δ).submatrix _root_.id Sum.inl := by
    exact congrArg (fun M : Matrix H (H ⊕ W) K => M.submatrix _root_.id Sum.inl)
      (atParam_line' Γ Δ t)
  have hG (t : K) : atParam G t=(Γ+t • Δ).submatrix _root_.id Sum.inr := by
    exact congrArg (fun M : Matrix H (H ⊕ W) K => M.submatrix _root_.id Sum.inr)
      (atParam_line' Γ Δ t)
  have hA0 : atParam A 0=1 := by rw [hA,zero_smul,add_zero,hPivot]
  let Z := Matrix.fromBlocks A.transpose 0 G.transpose (1 : Matrix W W K[X])
  let P : Matrix W (H ⊕ W) K := Matrix.of fun i j =>
    match j with | .inl _ => 0 | .inr k => (1 : Matrix W W K) i k
  let R := P.map Polynomial.C*Z.adjugate
  let T : Matrix V W K[X] := (gaugeWordNumerator293 B N).submatrix _root_.id Sum.inr
  obtain ⟨e0,eArc⟩ := normalized_gale_third_graph317 (V:=V) A G hA0
  have hZ0 : Z.det.eval 0=1 := e0
  have hN0 : atParam N 0=f := (coeff_zero_matrix132 N).symm.trans hN0c
  have hZ (t : K) : atParam Z t=Matrix.fromBlocks ((atParam A t).transpose) 0
      ((atParam G t).transpose) (1 : Matrix W W K) := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · rfl
    · simp [Z,atParam]
    · rfl
    · by_cases h : i=j <;> simp [Z,atParam,h]
  refine ⟨d,Z.det,p*Z.det,R,T,N,hd,hZ0,by simp [hp,hZ0],hN0,hN1,?_,?_,?_⟩
  · change (atParam (gaugeWordNumerator293 B N) 0).submatrix _root_.id Sum.inr=_
    rw [gauge_word_at293,hN0]
  · have h := ((genuine_third_pivot_arc316 (V:=V) Z P (by
        rw [← eval_det,hZ0]; exact one_ne_zero)).2 0
        (by rw [hZ0]; exact one_ne_zero) 0 0 (by rw [Matrix.zero_mul,Matrix.zero_mul])).1
    change (Z.det.eval 0)⁻¹ • atParam R 0 * atParam Z 0=P at h
    rw [hZ0,inv_one,one_smul,hZ 0,hA0,hG 0,zero_smul,add_zero] at h
    simpa only [Matrix.transpose_one] using h
  ·
    intro t ht
    rw [Polynomial.eval_mul,mul_ne_zero_iff] at ht
    obtain ⟨hdt,_,hKernel⟩ := hPath t ht.1
    let F := pairValues B ((d.eval t)⁻¹ • atParam N t)
    have hScaled : F=(d.eval t)⁻¹ • pairValues B (atParam N t) := by
      have h := gauge_word_add_scale293 B (atParam N t) 0 (d.eval t)⁻¹
      have hz : pairValues B (0 : Matrix ((i : H ⊕ W) × C i) Unit K)=0 := by
        apply Matrix.ext
        intro i j
        simp [pairValues]
      simpa only [add_zero,hz] using h
    have hT : (d.eval t)⁻¹ • atParam T t=F.submatrix _root_.id Sum.inr := by
      rw [hScaled, ← gauge_word_at293]
      rfl
    have hFrame : F*atParam Z t=((d.eval t)⁻¹ • atParam T t)*P := by
      rw [hZ t,hA,hG,hT]
      exact actual_gale_word_frame319 B (Γ+t • Δ) ((d.eval t)⁻¹ • atParam N t) hKernel
    exact ⟨hdt,ht.2,eArc t ht.2 _ _ hFrame,hT⟩

#print axioms actual_fixed_pair_physical_arc320
end
end RectangularH3.Projective.MotionLift
