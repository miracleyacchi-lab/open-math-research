import Mathlib.LinearAlgebra.Matrix.Dual
import HigherFlagMovement142
import ProjectivePolynomialConormal140


namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J D U : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D] [Fintype U]

omit [DecidableEq J] in
private theorem projective_faithful143 (A : Matrix I J K) (P : Matrix D I K)
    (Q : Matrix J D K) (hA : A.rank ≤ Fintype.card D) (hB : (P*A*Q).det ≠ 0) :
    LinearMap.ker (P*A).mulVecLin = LinearMap.ker A.mulVecLin := by
  have hr : (P*A).rank = A.rank := by
    have hs : Fintype.card D ≤ (P*A).rank :=
      (rank_of_det_ne_zero hB).ge.trans (rank_mul_le_left _ _)
    exact (rank_mul_le_right P A).antisymm (hA.trans hs)
  exact (Submodule.eq_of_le_of_finrank_le
    (show LinearMap.ker A.mulVecLin ≤ LinearMap.ker (P*A).mulVecLin by
      rw [Matrix.mulVecLin_mul]
      exact LinearMap.ker_le_ker_comp _ _)
    (by
      have hp := LinearMap.finrank_range_add_finrank_ker (P*A).mulVecLin
      have ha := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      change (P*A).rank + _ = _ at hp
      change A.rank + _ = _ at ha
      omega)).symm

def clearedKernelProjector143 (A : Matrix I J K) (P : Matrix D I K) (Q : Matrix J D K) :
    Matrix J J K :=
  (P*A*Q).det • (1 : Matrix J J K) - Q*(P*A*Q).adjugate*(P*A)

theorem cleared_kernel_projector_range143 (A : Matrix I J K) (P : Matrix D I K)
    (Q : Matrix J D K) (hA : A.rank ≤ Fintype.card D) (hB : (P*A*Q).det ≠ 0) :
    LinearMap.range (clearedKernelProjector143 A P Q).mulVecLin =
      LinearMap.ker A.mulVecLin := by
  let W := P*A
  let B := W*Q
  let d := B.det
  let N := clearedKernelProjector143 A P Q
  have hn : N = d • (1 : Matrix J J K) - Q*B.adjugate*W := rfl
  have hd : d ≠ 0 := hB
  have hf : LinearMap.ker W.mulVecLin = LinearMap.ker A.mulVecLin :=
    projective_faithful143 A P Q hA hB
  have hW : W*N=0 := by
    rw [hn,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
    have he : W*(Q*B.adjugate*W) = (B*B.adjugate)*W := by
      simp only [B, Matrix.mul_assoc]
    rw [he,Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,sub_self]
  change LinearMap.range N.mulVecLin=_
  rw [← hf]
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [← LinearMap.comp_apply,← Matrix.mulVecLin_mul,hW]
    simp
  · intro y hy
    refine ⟨d⁻¹ • y,?_⟩
    have hy0 : W *ᵥ y = 0 := LinearMap.mem_ker.mp hy
    rw [map_smul,hn,Matrix.mulVecLin_apply,Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hy0, Matrix.mulVec_zero,
      sub_zero,smul_smul, inv_mul_cancel₀ hd,one_smul]

omit [Fintype U] in
private theorem parameter_sub143 {X Y : Type*} (A B : Matrix X Y K[X]) (t : K) :
    atParam (A-B) t = atParam A t-atParam B t := by
  ext i j
  simp [atParam]

omit [Fintype U] in
private theorem parameter_smul143 {X Y : Type*} (d : K[X]) (A : Matrix X Y K[X]) (t : K) :
    atParam (d • A) t = d.eval t • atParam A t := by
  ext i j
  simp [atParam,smul_eq_mul]

theorem polynomial_true_kernel_frameOn143 (F : Matrix I J K[X])
    (e : K[X]) (he : e.eval 0 ≠ 0)
    (hmax : ∀ t : K, e.eval t ≠ 0 → (atParam F t).rank ≤ (atParam F 0).rank) :
    ∃ (N : Matrix J J K[X]) (d : K[X]), d.eval 0 ≠ 0 ∧
      ∀ t : K, d.eval t ≠ 0 → e.eval t ≠ 0 ∧
        LinearMap.range (atParam N t).mulVecLin = LinearMap.ker (atParam F t).mulVecLin := by
  classical
  obtain ⟨P,Q,hUnit⟩ := range_compression131 (atParam F 0)
  let W := P.map C * F
  let B := W * Q.map C
  let d := B.det
  let N := d • (1 : Matrix J J K[X]) - Q.map C * B.adjugate * W
  have WF : ∀ t : K, atParam W t = P * (atParam F t) := by
    intro t
    simp [W,atParam_mul,atParam_const]
  have BF : ∀ t : K, atParam B t = P*(atParam F t)*Q := by
    intro t
    simp [B,atParam_mul,atParam_const,WF]
  have hd0 : d.eval 0 = 1 := by
    change B.det.eval 0 = 1
    rw [eval_det,BF,hUnit,Matrix.det_one]
  refine ⟨N,e*d,by simp [he,hd0],fun t ht => ?_⟩
  rw [eval_mul,mul_ne_zero_iff] at ht
  refine ⟨ht.1,?_⟩
  have eB : (P*(atParam F t)*Q).det ≠ 0 := by simpa only [d,eval_det,BF] using ht.2
  have hN : atParam N t = clearedKernelProjector143 (atParam F t) P Q := by
    have hOne : atParam (1 : Matrix J J K[X]) t = 1 := by
      ext i j
      by_cases h : i=j <;> simp [atParam,Matrix.one_apply,h]
    have hAdj : atParam B.adjugate t = (atParam B t).adjugate := by
      exact (RingHom.map_adjugate (Polynomial.evalRingHom t) B)
    simp only [N,parameter_sub143,parameter_smul143,hOne,atParam_mul,atParam_const,
      hAdj,WF,BF,clearedKernelProjector143,d,eval_det]
  rw [hN]
  exact cleared_kernel_projector_range143 _ _ _ (by simpa only [Fintype.card_fin] using hmax t ht.1) eB


private theorem transpose_kernel_is_annihilator143 [DecidableEq U] (M : Matrix U J K)
    (w : U → K) :
    w ∈ LinearMap.ker M.transpose.mulVecLin ↔
      ∀ v ∈ LinearMap.range M.mulVecLin, w ⬝ᵥ v = 0 := by
  simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply]
  have hTr : w ᵥ* M=M.transpose *ᵥ w := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose M.transpose w
  constructor
  · intro hw v
    rintro ⟨u,rfl⟩
    change w ⬝ᵥ (M *ᵥ u)=0
    rw [dotProduct_mulVec,hTr,hw,zero_dotProduct]
  · intro hw
    funext i
    have h := hw (M *ᵥ Pi.single i (1:K)) (LinearMap.mem_range_self M.mulVecLin _)
    rw [dotProduct_mulVec,hTr,dotProduct_single_one] at h
    exact h

/-- A polynomial frame for the dual annihilator of the genuine
bordered-kernel readout, along its EXACT common regular parameters.
The projected-rank hypothesis is a rank of the real readout, not a
separate hypothetical flag. -/
theorem polynomial_actual_outer_frame143 [DecidableEq U]
    (F : Matrix I J K[X]) (X : Matrix U J K) (e : K[X]) (he : e.eval 0≠0)
    (hF : ∀ t : K, e.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (hS : ∀ t : K, e.eval t≠0 →
      finrank K ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin) ≤
        finrank K ((LinearMap.ker (atParam F 0).mulVecLin).map X.mulVecLin)) :
    ∃ (Z : Matrix U U K[X]) (d : K[X]), d.eval 0≠0 ∧ ∀ t : K, d.eval t≠0 →
      e.eval t≠0 ∧ ∀ w : U → K,
        w ∈ LinearMap.range (atParam Z t).mulVecLin ↔
          ∀ v ∈ ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin),
            w ⬝ᵥ v=0 := by
  obtain ⟨N,a,ha,hN⟩ := polynomial_true_kernel_frameOn143 F e he hF
  let M := X.map C * N
  have hM (t : K) (ht : a.eval t≠0) :
      LinearMap.range (atParam M t).mulVecLin =
        (LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin := by
    rw [show atParam M t=X*atParam N t by simp [M,atParam_mul,atParam_const],
      Matrix.mulVecLin_mul, LinearMap.range_comp,(hN t ht).2]
  have hMt (t : K) : atParam M.transpose t = (atParam M t).transpose := rfl
  have hRank (t : K) (ht : a.eval t≠0) :
      (atParam M.transpose t).rank≤(atParam M.transpose 0).rank := by
    rw [hMt,hMt,Matrix.rank_transpose,Matrix.rank_transpose]
    change finrank K (LinearMap.range (atParam M t).mulVecLin) ≤
      finrank K (LinearMap.range (atParam M 0).mulVecLin)
    rw [hM t ht,hM 0 ha]
    exact hS t (hN t ht).1
  obtain ⟨Z,d,hd,hZ⟩ := polynomial_true_kernel_frameOn143 M.transpose a ha hRank
  refine ⟨Z,d,hd,fun t ht => ⟨(hN t (hZ t ht).1).1,fun w => ?_⟩⟩
  rw [(hZ t ht).2,hMt,← hM t (hZ t ht).1]
  exact transpose_kernel_is_annihilator143 _ w


omit [DecidableEq J] [Fintype I] [Fintype J] [Fintype U] in
/-- Vanishing on the genuine common chart suffices for this elementary
coefficient calculation. -/
private theorem matrix_polynomial_zero_on_open143 [Infinite K] {X Y : Type*}
    (M : Matrix X Y K[X]) (e : K[X]) (he : e.eval 0≠0)
    (h : ∀ t : K, e.eval t≠0 → atParam M t=0) : M=0 := by
  have he' : e≠0 := by intro hz; simp [hz] at he
  apply Matrix.ext
  intro i j
  change M i j=0
  apply (mul_eq_zero.mp ?_).resolve_right he'
  apply Polynomial.funext
  intro t
  rw [eval_mul,eval_zero]
  by_cases ht : e.eval t=0
  · rw [ht,mul_zero]
  · have hz : (M i j).eval t=0 := congrFun (congrFun (h t ht) i) j
    rw [hz,zero_mul]

/-- First-order matching of the literal outer flag at a genuine moving
word. It needs no moving dual multiplier and no incidence genericity:
continue each old true kernel vector and differentiate its actual
annihilation by P(t). -/
theorem actual_border_arc_kernel_first143 [Infinite K] [DecidableEq U]
    (F : Matrix I J K[X]) (X : Matrix U J K) (P : Matrix U Unit K[X])
    (e : K[X]) (he : e.eval 0≠0)
    (hmax : ∀ t : K, e.eval t≠0 → (atParam F t).rank≤(atParam F 0).rank)
    (hP : ∀ t : K, e.eval t≠0 → dotProductEquiv K U ((atParam P t).col ()) ∈
      ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator)
    (s : K) (dF : Matrix I J K) (dP : Matrix U Unit K)
    (hF : pCoeff 1 F=s • atParam F 0+dF)
    (hPc : pCoeff 1 P=s • atParam P 0+dP)
    (l : Module.Dual K (I → K))
    (hl : ∀ v : J → K, l ((atParam F 0) *ᵥ v)=
      dotProductEquiv K U ((atParam P 0).col ()) (X *ᵥ v))
    (v : J → K) (hv : v ∈ LinearMap.ker (atParam F 0).mulVecLin) :
    dotProductEquiv K U (dP.col ()) (X *ᵥ v)=l (dF *ᵥ v) := by
  classical
  obtain ⟨N,d,hd,hN⟩ := polynomial_true_kernel_frameOn143 F e he hmax
  obtain ⟨u,hu⟩ := (hN 0 hd).2 ▸ hv
  let A : Matrix J Unit K := Matrix.of fun i _ => u i
  let V := N*A.map C
  have hEval (t : K) : atParam V t=atParam N t*A := by
    simp [V,atParam_mul,atParam_const]
  have hAt (t : K) : (atParam V t).col ()=(atParam N t).mulVecLin u := by
    rw [hEval]
    rfl
  have hV0 : (atParam V 0).col ()=v := by rw [hAt,hu]
  have hV (t : K) (ht : d.eval t≠0) :
      (atParam V t).col () ∈ LinearMap.ker (atParam F t).mulVecLin := by
    rw [hAt,← (hN t ht).2]
    exact LinearMap.mem_range_self _ _
  have hFV : F*V=0 := by
    apply matrix_polynomial_zero_on_open143 _ d hd
    intro t ht
    rw [atParam_mul]
    apply Matrix.ext
    intro i j
    cases j
    exact congrFun (LinearMap.mem_ker.mp (hV t ht)) i
  let Y := X.map C*V
  have hY (t : K) : atParam Y t=X*atParam V t := by
    simp [Y,atParam_mul,atParam_const]
  have hXY (t : K) : (atParam Y t).col ()=X *ᵥ (atParam V t).col () := by
    rw [hY]
    rfl
  have hPY : P.transpose*Y=0 := by
    apply matrix_polynomial_zero_on_open143 _ d hd
    intro t ht
    rw [atParam_mul,show atParam P.transpose t=(atParam P t).transpose by rfl]
    apply Matrix.ext
    intro i j
    cases i
    cases j
    change dotProductEquiv K U ((atParam P t).col ()) ((atParam Y t).col ())=0
    rw [hXY]
    exact (Submodule.mem_dualAnnihilator _).mp (hP t (hN t ht).1) _
      (Submodule.mem_map_of_mem (hV t ht))
  let v' := (pCoeff 1 V).col ()
  have hF1 := congrArg (pCoeff 1) hFV
  rw [pCoeff_mul_one,coeff_zero_matrix132 F,coeff_zero_matrix132 V,hF] at hF1
  have hF1' : dF *ᵥ v+atParam F 0 *ᵥ v'=0 := by
    have hh := congrArg (fun M : Matrix I Unit K => M.col ()) hF1
    change ((s • atParam F 0+dF) *ᵥ (atParam V 0).col ()+
      atParam F 0 *ᵥ v')=0 at hh
    have hv0 : atParam F 0 *ᵥ v=0 := LinearMap.mem_ker.mp hv
    rw [hV0,Matrix.add_mulVec,Matrix.smul_mulVec,hv0,smul_zero,zero_add] at hh
    exact hh
  have hY1 : pCoeff 1 Y=X*pCoeff 1 V := by
    have hX1 : pCoeff 1 (X.map C)=0 := by
      apply Matrix.ext
      intro i j
      simp [pCoeff]
    rw [show Y=X.map C*V by rfl,pCoeff_mul_one,hX1,Matrix.zero_mul,zero_add,
      coeff_zero_matrix132,atParam_const]
  have hXv' : (pCoeff 1 Y).col ()=X *ᵥ v' := by
    rw [hY1]
    rfl
  have hPY1 := congrArg (pCoeff 1) hPY
  rw [pCoeff_mul_one,coeff_zero_matrix132 P.transpose,coeff_zero_matrix132 Y] at hPY1
  have hPY1' :
      dotProductEquiv K U (dP.col ()) (X *ᵥ v)+
        dotProductEquiv K U ((atParam P 0).col ()) (X *ᵥ v')=0 := by
    have hh := congrFun (congrFun hPY1 ()) ()
    change dotProductEquiv K U ((pCoeff 1 P).col ()) ((atParam Y 0).col ())+ 
      dotProductEquiv K U ((atParam P 0).col ()) ((pCoeff 1 Y).col ())=0 at hh
    rw [hPc,hXY,hV0,hXv'] at hh
    have hc : (s • atParam P 0+dP).col ()=s • (atParam P 0).col ()+dP.col () := rfl
    have hAnn : dotProductEquiv K U ((atParam P 0).col ()) (X *ᵥ v)=0 :=
      (Submodule.mem_dualAnnihilator _).mp (hP 0 he) _ (Submodule.mem_map_of_mem hv)
    rw [hc,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,hAnn,smul_zero,zero_add] at hh
    exact hh
  have hA := congrArg l hF1'
  rw [map_add,map_zero] at hA
  rw [← hl v'] at hPY1'
  exact add_right_cancel (hPY1'.trans hA.symm)

#print axioms actual_border_arc_kernel_first143

#print axioms polynomial_true_kernel_frameOn143
#print axioms polynomial_actual_outer_frame143
end
end RectangularH3.Projective


namespace RectangularH3.Projective
open Matrix LinearMap Module
noncomputable section

variable {K U A B V : Type*} [Field K]
  [AddCommGroup U] [Module K U]
  [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B]
  [AddCommGroup V] [Module K V]

/-- The true outer flag uses one dual bordered kernel. At a fixed
configuration, choose linear lifts of all its elements to this
kernel. No independent movement of the contact plane is asserted. -/
theorem higher_true_border_dual_section143 (F : A →ₗ[K] B) (X : A →ₗ[K] V) :
    let S := (LinearMap.ker F).map X
    let Z := S.dualAnnihilator
    ∃ Q : Z →ₗ[K] Module.Dual K B, ∀ z v, Q z (F v)=z.val (X v) := by
  dsimp only
  let S := (LinearMap.ker F).map X
  let Z := S.dualAnnihilator
  let r := X.dualMap.comp Z.subtype
  have hr (z : Z) : r z ∈ LinearMap.range F.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro a ha
    exact (Submodule.mem_dualAnnihilator _).mp z.property _ (Submodule.mem_map_of_mem ha)
  let r' := r.codRestrict (LinearMap.range F.dualMap) hr
  let : Module.Free K (LinearMap.range F.dualMap) :=
    Module.Free.of_divisionRing K (LinearMap.range F.dualMap)
  let : Module.Projective K (LinearMap.range F.dualMap) := Module.Projective.of_free
  obtain ⟨ι,hι⟩ := F.dualMap.rangeRestrict.exists_rightInverse_of_surjective
    F.dualMap.range_rangeRestrict
  refine ⟨ι.comp r',fun z v => ?_⟩
  have h := congrArg Subtype.val (LinearMap.congr_fun hι (r' z))
  exact LinearMap.congr_fun h v

/-- Literal same-fibre Z motion as a linear map on the actual common
word-velocity space U. Any genuine first-coefficient identity of a
border arc with the selected initial lift gives precisely this map,
modulo the old Z; the derivative of the lift on B drops out. -/
theorem higher_true_border_linear_motion_on_kernel143
    (F : A →ₗ[K] B) (X : A →ₗ[K] V) (dF : U →ₗ[K] (A →ₗ[K] B)) :
    let S := (LinearMap.ker F).map X
    let Z := S.dualAnnihilator
    ∃ (Q : Z →ₗ[K] Module.Dual K B)
      (dZ : U →ₗ[K] (Z →ₗ[K] Module.Dual K V ⧸ Z)),
      (∀ z v, Q z (F v)=z.val (X v)) ∧
      ∀ u z (z' : Module.Dual K V),
        (∀ v ∈ LinearMap.ker F, z' (X v)=Q z (dF u v)) → dZ u z=Z.mkQ z' := by
  dsimp only
  let S := (LinearMap.ker F).map X
  let Z := S.dualAnnihilator
  obtain ⟨Q,hQ⟩ := higher_true_border_dual_section143 F X
  let Xr : LinearMap.ker F →ₗ[K] S :=
    (X.comp (LinearMap.ker F).subtype).codRestrict S
      (fun v => Submodule.mem_map_of_mem v.property)
  have hx : LinearMap.range Xr=⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨s,hs⟩
    obtain ⟨v,hv,rfl⟩ := hs
    exact ⟨⟨v,hv⟩,rfl⟩
  obtain ⟨l,hl⟩ := Xr.exists_rightInverse_of_surjective hx
  have hlX (s : S) : X (l s).val=s.val :=
    congrArg Subtype.val (LinearMap.congr_fun hl s)
  let D : U →ₗ[K] (Z →ₗ[K] Module.Dual K S) :=
    { toFun := fun u =>
        { toFun := fun z => (Q z).comp ((dF u).comp ((LinearMap.ker F).subtype.comp l))
          map_add' := by
            intro z w
            ext s
            change Q (z+w) (dF u (l s).val) =
              Q z (dF u (l s).val)+Q w (dF u (l s).val)
            rw [map_add,LinearMap.add_apply]
          map_smul' := by
            intro a z
            ext s
            change Q (a • z) (dF u (l s).val)=a • Q z (dF u (l s).val)
            rw [map_smul,LinearMap.smul_apply] }
      map_add' := by
        intro u v
        ext z s
        change Q z (dF (u+v) (l s).val)=Q z (dF u (l s).val)+Q z (dF v (l s).val)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro a u
        ext z s
        change Q z (dF (a • u) (l s).val)=a • Q z (dF u (l s).val)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  let dZ := (LinearMap.llcomp K Z _ _ (Subspace.quotAnnihilatorEquiv S).symm.toLinearMap).comp D
  refine ⟨Q,dZ,hQ,fun u z z' h => ?_⟩
  apply (Subspace.quotAnnihilatorEquiv S).injective
  have hq := Subspace.quotAnnihilatorEquiv_apply S z'
  change (Subspace.quotAnnihilatorEquiv S) (Z.mkQ z') = S.dualRestrict z' at hq
  change (Subspace.quotAnnihilatorEquiv S) ((Subspace.quotAnnihilatorEquiv S).symm (D u z)) =
    (Subspace.quotAnnihilatorEquiv S) (Z.mkQ z')
  rw [LinearEquiv.apply_symm_apply,hq]
  ext s
  change Q z (dF u (l s).val)=z' s.val
  have he := h (l s).val (l s).property
  rw [hlX] at he
  exact he.symm


/-- A direct link to the checked HIGHER charge. The only local-to-global
input here is the first coefficient of the actual border along the
same labelled support arc, with the original pair readout X fixed. -/
theorem higher_bordered_charge_from_literal_kernel_paths143
    [FiniteDimensional K U] [FiniteDimensional K V]
    (F : A →ₗ[K] B) (X : A →ₗ[K] V) (dF : U →ₗ[K] (A →ₗ[K] B))
    (P : Submodule K (Module.Dual K V))
    (hPZ : P ≤ ((LinearMap.ker F).map X).dualAnnihilator)
    (dP : U →ₗ[K] (P →ₗ[K] Module.Dual K V ⧸ P))
    (hArc : ∀ u p (l : Module.Dual K B), (∀ v, l (F v)=p.val (X v)) →
      ∃ z' : Module.Dual K V, dP u p=P.mkQ z' ∧
        ∀ v ∈ LinearMap.ker F, z' (X v)=l (dF u v))
    (ν r w c : ℕ) (hν : 0<ν)
    (hSplit : finrank K P=c ∨ finrank K P=finrank K ((LinearMap.ker F).map X).dualAnnihilator)
    (hRank : finrank K (LinearMap.range dP)+c*finrank K P=ν+r*w) :
    let Z := ((LinearMap.ker F).map X).dualAnnihilator
    ∃ dZ : U →ₗ[K] (Z →ₗ[K] Module.Dual K V ⧸ Z),
      (∀ u p, Submodule.factor hPZ (dP u p)=dZ u ⟨p.val,hPZ p.property⟩) ∧
      1+r*w ≤ finrank K (LinearMap.range dZ)+c*finrank K Z := by
  dsimp only
  obtain ⟨Q,dZ,hQ,hZ⟩ := higher_true_border_linear_motion_on_kernel143 F X dF
  have hCompat (u : U) (p : P) :
      Submodule.factor hPZ (dP u p)=dZ u ⟨p.val,hPZ p.property⟩ := by
    let z : ((LinearMap.ker F).map X).dualAnnihilator := ⟨p.val,hPZ p.property⟩
    obtain ⟨z',hr,he⟩ := hArc u p (Q z) (hQ z)
    rw [hr,Submodule.factor_mk]
    exact (hZ u z z' he).symm
  refine ⟨dZ,hCompat,?_⟩
  exact higher_actual_motion_charge142 _ _ _ _ _ _ _ _ hν
    (Submodule.finrank_mono hPZ) hSplit hRank
    (higher_flag_motion_quotient_budget142 _ _ hPZ dP dZ hCompat)

#print axioms higher_bordered_charge_from_literal_kernel_paths143
#print axioms higher_true_border_dual_section143
#print axioms higher_true_border_linear_motion_on_kernel143

end
end RectangularH3.Projective

namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I J V U : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- At each vertical source choose ONE actual word numerator/pair
quotient. Both P and the whole actual Z specialize in that same word.
The output is the rank bound for the specified realized Z motion, not
an unrelated linear map that happens to fit the support on P. -/
theorem higher_charge_of_same_realized_flag143
    (B : Matrix I J K) (X : Matrix V J K) (dB : U →ₗ[K] Matrix I J K)
    (P : Submodule K (Module.Dual K (V → K)))
    (Z : Submodule K (Module.Dual K (V → K)))
    (hZ : Z=((LinearMap.ker B.mulVecLin).map X.mulVecLin).dualAnnihilator)
    (hPZ : P≤Z)
    (dP : U →ₗ[K] (P →ₗ[K] Module.Dual K (V → K) ⧸ P))
    (dZ : U →ₗ[K] (Z →ₗ[K] Module.Dual K (V → K) ⧸ Z))
    (hPaths : ∀ u : U, ∃ (F : Matrix I J K[X]) (e : K[X]) (s : K),
      e.eval 0≠0 ∧ atParam F 0=B ∧
      (∀ t : K, e.eval t≠0 → (atParam F t).rank≤B.rank) ∧
      pCoeff 1 F=s • B+dB u ∧
      (∀ p : P, ∃ (N : Matrix V Unit K[X]) (v : Matrix V Unit K),
        dotProductEquiv K V ((atParam N 0).col ())=p.val ∧
        pCoeff 1 N=s • atParam N 0+v ∧
        dP u p=P.mkQ (dotProductEquiv K V (v.col ())) ∧
        ∀ t : K, e.eval t≠0 → dotProductEquiv K V ((atParam N t).col ()) ∈
          ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator) ∧
      (∀ z : Z, ∃ (N : Matrix V Unit K[X]) (v : Matrix V Unit K),
        dotProductEquiv K V ((atParam N 0).col ())=z.val ∧
        pCoeff 1 N=s • atParam N 0+v ∧
        dZ u z=Z.mkQ (dotProductEquiv K V (v.col ())) ∧
        ∀ t : K, e.eval t≠0 → dotProductEquiv K V ((atParam N t).col ()) ∈
          ((LinearMap.ker (atParam F t).mulVecLin).map X.mulVecLin).dualAnnihilator))
    (ν r w c : ℕ) (hν : 0<ν)
    (hSplit : finrank K P=c ∨ finrank K P=finrank K Z)
    (hRank : finrank K (LinearMap.range dP)+c*finrank K P=ν+r*w) :
    (∀ u p, Submodule.factor hPZ (dP u p)=dZ u ⟨p.val,hPZ p.property⟩) ∧
      1+r*w ≤ finrank K (LinearMap.range dZ)+c*finrank K Z := by
  subst Z
  let S := (LinearMap.ker B.mulVecLin).map X.mulVecLin
  let Z := S.dualAnnihilator
  obtain ⟨Q,_,hQ,hQread⟩ := higher_true_border_linear_motion_on_kernel143 B.mulVecLin X.mulVecLin
    (Matrix.toLin'.toLinearMap.comp dB)
  have hCompat (u : U) (p : P) : Submodule.factor hPZ (dP u p)=dZ u ⟨p.val,hPZ p.property⟩ := by
    let z : Z := ⟨p.val,hPZ p.property⟩
    obtain ⟨F,e,s,he,h0,hMax,hF,hPArc,hZArc⟩ := hPaths u
    obtain ⟨NP,vP,hP0,hP1,hPm,hPa⟩ := hPArc p
    obtain ⟨NZ,vZ,hZ0,hZ1,hZm,hZa⟩ := hZArc z
    have hMax' (t : K) (ht : e.eval t≠0) : (atParam F t).rank≤(atParam F 0).rank := by
      rw [h0]
      exact hMax t ht
    have hF' : pCoeff 1 F=s • atParam F 0+dB u := by rwa [h0]
    have hLp (v : J → K) : Q z (atParam F 0 *ᵥ v)=
        dotProductEquiv K V ((atParam NP 0).col ()) (X *ᵥ v) := by
      rw [h0,hP0]
      exact hQ z v
    have hLz (v : J → K) : Q z (atParam F 0 *ᵥ v)=
        dotProductEquiv K V ((atParam NZ 0).col ()) (X *ᵥ v) := by
      rw [h0,hZ0]
      exact hQ z v
    have haP (v : J → K) (hv : v ∈ LinearMap.ker B.mulVecLin) :
        dotProductEquiv K V (vP.col ()) (X *ᵥ v)=Q z (dB u *ᵥ v) :=
      actual_border_arc_kernel_first143 F X NP e he hMax' hPa s (dB u) vP hF' hP1 _ hLp v
        (by rwa [h0])
    have haZ (v : J → K) (hv : v ∈ LinearMap.ker B.mulVecLin) :
        dotProductEquiv K V (vZ.col ()) (X *ᵥ v)=Q z (dB u *ᵥ v) :=
      actual_border_arc_kernel_first143 F X NZ e he hMax' hZa s (dB u) vZ hF' hZ1 _ hLz v
        (by rwa [h0])
    rw [hPm,Submodule.factor_mk,hZm]
    exact (hQread u z (dotProductEquiv K V (vP.col ())) haP).symm.trans
      (hQread u z (dotProductEquiv K V (vZ.col ())) haZ)
  refine ⟨hCompat,?_⟩
  exact higher_actual_motion_charge142 _ _ _ _ _ _ _ _ hν
    (Submodule.finrank_mono hPZ) hSplit hRank
    (higher_flag_motion_quotient_budget142 _ _ hPZ dP dZ hCompat)

#print axioms higher_charge_of_same_realized_flag143

end
end RectangularH3.Projective


namespace RectangularH3.Projective
open LinearMap Module
noncomputable section

variable {K U T L Z C W : Type*} [Field K]
  [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [AddCommGroup L] [Module K L]
  [AddCommGroup Z] [Module K Z]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  [AddCommGroup W] [Module K W]

/-- Pointwise charged incidence. The record and flag differential is
bounded by the tangent kernel of one incidence. Every true fixed-record
Gale direction contributes vertically to the very same rank account. -/
theorem higher_pointwise_charged_incidence143
    (record : T →ₗ[K] L) (flag : T →ₗ[K] Z)
    (gale : U →ₗ[K] T) (hVertical : record.comp gale=0)
    (hRecord : Function.Surjective record)
    (linearize : C →ₗ[K] W) (hConstraints : Function.Surjective linearize)
    (actual : T →ₗ[K] C) (hActual : linearize.comp actual=0)
    (forget : C →ₗ[K] L × Z) (hForget : forget.comp actual=record.prod flag) :
    finrank K L + finrank K (LinearMap.range (flag.comp gale)) + finrank K W ≤
      finrank K C := by
  have hVert : LinearMap.range (flag.comp gale) ≤ (LinearMap.ker record).map flag := by
    rintro _ ⟨u,rfl⟩
    refine ⟨gale u,LinearMap.mem_ker.mpr ?_,rfl⟩
    exact DFunLike.congr_fun hVertical u
  have hl := rank_projected_kernel record flag
  rw [LinearMap.range_eq_top.mpr hRecord,finrank_top] at hl
  have hz := Submodule.finrank_mono hVert
  have hActualRange : LinearMap.range actual ≤ LinearMap.ker linearize := by
    rintro _ ⟨t,rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hActual t)
  have hIncidence : finrank K (LinearMap.range (record.prod flag)) ≤
      finrank K (LinearMap.ker linearize) := by
    have hsub : LinearMap.range (record.prod flag) ≤
        (LinearMap.ker linearize).map forget := by
      rw [← hForget,LinearMap.range_comp]
      exact Submodule.map_mono hActualRange
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le forget (LinearMap.ker linearize))
  have hC := linearize.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hConstraints,finrank_top] at hC
  omega

#print axioms higher_pointwise_charged_incidence143

end
end RectangularH3.Projective

namespace RectangularH3.Projective
open LinearMap Module
noncomputable section
variable {K U T L Z Z₀ C W : Type*} [Field K]
  [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [AddCommGroup L] [Module K L]
  [AddCommGroup Z] [Module K Z] [AddCommGroup Z₀] [Module K Z₀]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  [AddCommGroup W] [Module K W]

/-- Combine the literal same-fibre Gale charge with the differential
of the actual pointwise incidence. The record and Gale directions are
not assumed independent; the Gale directions have zero record
derivative, and the stated chart identification is imposed. -/
theorem higher_pointwise_comparison_of_actual_charge143
    (record : T →ₗ[K] L) (flag : T →ₗ[K] Z)
    (gale : U →ₗ[K] T) (hVertical : record.comp gale=0)
    (hRecord : Function.Surjective record)
    (dZ : U →ₗ[K] Z₀) (chart : Z₀ ≃ₗ[K] Z)
    (hChart : flag.comp gale=chart.toLinearMap.comp dZ)
    (linearize : C →ₗ[K] W) (hConstraints : Function.Surjective linearize)
    (actual : T →ₗ[K] C) (hActual : linearize.comp actual=0)
    (forget : C →ₗ[K] L × Z) (hForget : forget.comp actual=record.prod flag)
    (rw cp budget overhead fee : ℕ)
    (hCharge : 1+rw≤finrank K (LinearMap.range dZ)+cp)
    (hSpace : finrank K C≤finrank K L+budget+overhead)
    (hCost : overhead+fee≤finrank K W) :
    fee+((1+rw)-cp)≤budget := by
  have H := higher_pointwise_charged_incidence143 record flag gale hVertical hRecord
    linearize hConstraints actual hActual forget hForget
  rw [hChart,LinearMap.range_comp,LinearEquiv.finrank_map_eq] at H
  omega

#print axioms higher_pointwise_comparison_of_actual_charge143

end
end RectangularH3.Projective
