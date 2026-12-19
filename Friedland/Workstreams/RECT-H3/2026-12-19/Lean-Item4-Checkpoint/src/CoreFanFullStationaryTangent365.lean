import CoreFanFullStationaryAssembly362
import CoreFanFullStationaryRadical361

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective.MotionLift
noncomputable section

def literalBorderFirst365 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r) :
    (PairArm300 a b → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin c → ℂ) :=
  (dotProductEquiv ℂ (Fin c)).toLinearMap.comp
    (T.transpose.mulVecLin.comp (literalPairMatrix362 m i).mulVecLin)

def literalBorderHess365 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r) :
    (PairArm300 a b → ℂ) →ₗ[ℂ] Module.Dual ℂ (PairArm300 a b → ℂ) :=
  (dotProductEquiv ℂ (PairArm300 a b)).toLinearMap.comp (literalHessMatrix362 m T i).mulVecLin

theorem literal_hess_symmetric365 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r)
    (x y : PairArm300 a b → ℂ) :
    literalBorderHess365 m T i x y=literalBorderHess365 m T i y x := by
  let H := literalHessMatrix362 m T i
  have hh : H.transpose=H := by
    ext (u|u) (v|v) <;> rfl
  change (H *ᵥ x) ⬝ᵥ y=(H *ᵥ y) ⬝ᵥ x
  have hv : y ᵥ* H=H.transpose *ᵥ y := by
    simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose H.transpose y
  rw [dotProduct_comm (H *ᵥ x) y,dotProduct_mulVec,hv,hh]

set_option maxHeartbeats 1800000 in
/-- The stationary support perturbation is an actual literal incidence
tangent.  It maps the selected independent third preimage u to phi, keeps
the selected pair and its third mark stationary, and allows other pairs to
move as dictated by their actual restricted Hessians. -/
theorem actual_stationary_tangent365 {a b c r : ℕ} (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (i : Fin r) (u : Fin c → ℂ)
    (hu : u ∉ Submodule.span ℂ ({m.z i} : Set (Fin c → ℂ)))
    (φ : Fin a × Fin b → ℂ)
    (hRad : ∀ j, ∑ p : Fin a × Fin b, m.x j p.1*m.y j p.2*φ p=0)
    (hφ : ∀ j, dotProductEquiv ℂ (Fin a × Fin b) φ ∈
      (contactImage132 (literalBorderFirst365 m T j)
        (literalBorderHess365 m T j) (literalPairMatrix362 m j).mulVecLin).dualAnnihilator) :
    ∃ (v : Mark293 a b c r) (S : Matrix (Fin a × Fin b) (Fin c) ℂ),
      v.x i=0 ∧ v.y i=0 ∧ v.z i=0 ∧ S *ᵥ u=φ ∧
        literalJacVelocity357 m v *ᵥ (fun p => T p.1 p.2) +
          literalJac293 m *ᵥ (fun p => S p.1 p.2)=0 := by
  classical
  let P := Fin c → ℂ
  let W := Fin a × Fin b → ℂ
  let D := literalBorderFirst365 m T
  let H := literalBorderHess365 m T
  let X := fun j => (literalPairMatrix362 m j).mulVecLin
  let e := dotProductEquiv ℂ (Fin a × Fin b) φ
  let E (j : Fin r) : ℂ →ₗ[ℂ] Module.Dual ℂ (PairArm300 a b → ℂ) :=
    LinearMap.toSpanSingleton ℂ _ (e.comp (X j))
  have hCompat (j : Fin r) (scalar : ℂ) :
      (LinearMap.ker (D j)).subtype.dualMap (E j scalar) ∈
        (LinearMap.ker (restrictedHessian355 (D j) (H j))).dualAnnihilator := by
    have hr := stationary_radical_from_contact361 (D j) (H j) (X j) e (hφ j)
    change (LinearMap.ker (D j)).subtype.dualMap
      (scalar • e.comp (X j)) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ _ hr
  obtain ⟨U,η,z,_,hU,hη,hz,hEq⟩ :=
    stationary_contact_family355 (D:=ℂ) m.z i u hu 1 D H
      (literal_hess_symmetric365 m T) E hCompat
  let v : Mark293 a b c r :=
    ⟨fun j k => (η j).val (.inl k), fun j k => (η j).val (.inr k), z⟩
  let L : P →ₗ[ℂ] W := (LinearMap.toSpanSingleton ℂ W φ).comp U
  let S := L.toMatrix'
  have hL (p : P) : S *ᵥ p = U p • φ := LinearMap.toMatrix'_mulVec L p
  have hη' (j : Fin r) : (η j).val=pairMotion362 v j := by
    funext p
    cases p <;> rfl
  refine ⟨v,S,?_,?_,hz,?_,?_⟩
  · funext k
    exact congrFun (congrArg Subtype.val hη) (.inl k)
  · funext k
    exact congrFun (congrArg Subtype.val hη) (.inr k)
  · rw [hL,hU,one_smul]
  · apply assemble_stationary_literal_jet362 m v T S
    · intro j l
      have hS (p : Fin a × Fin b) : S p l=U (Pi.single l 1) * φ p := rfl
      simp_rw [hS,show ∀ (p : Fin a × Fin b), m.x j p.1*m.y j p.2*
          (U (Pi.single l 1)*φ p)=U (Pi.single l 1)*(m.x j p.1*m.y j p.2*φ p) by
            intro p; ring]
      rw [← Finset.mul_sum,hRad j,mul_zero]
    · intro j
      have hj : D j (η j).val=0 := LinearMap.mem_ker.mp (η j).property
      have hvec : T.transpose *ᵥ ((literalPairMatrix362 m j) *ᵥ (η j).val)=0 := by
        apply (dotProductEquiv ℂ (Fin c)).injective
        simpa only [D,literalBorderFirst365,LinearMap.comp_apply,Matrix.mulVecLin_apply,
          LinearEquiv.coe_coe,map_zero] using hj
      rwa [← hη']
    · intro j w
      have hj := DFunLike.congr_fun (hEq j) w
      have heval : (T.transpose *ᵥ ((literalPairMatrix362 m j) *ᵥ w)) ⬝ᵥ z j =
          ((literalPairMatrix362 m j) *ᵥ w) ⬝ᵥ (T *ᵥ z j) := by
        have hV := Matrix.vecMul_transpose T.transpose ((literalPairMatrix362 m j) *ᵥ w)
        rw [Matrix.transpose_transpose] at hV
        rw [dotProduct_mulVec,hV]
      change (literalHessMatrix362 m T j *ᵥ (η j).val) ⬝ᵥ w +
        (T.transpose *ᵥ ((literalPairMatrix362 m j) *ᵥ w)) ⬝ᵥ z j +
        U (m.z j) * (φ ⬝ᵥ ((literalPairMatrix362 m j) *ᵥ w))=0 at hj
      rw [heval,dotProduct_comm φ] at hj
      rw [← hη',hL,dotProduct_add,dotProduct_smul]
      linear_combination hj

#print axioms actual_stationary_tangent365
end
end RectangularH3.FortyEight.SmallWide
