import Mathlib.Data.Complex.Basic
import FBActualAmbientOrbitFinalProductV5_2039
import FBActualAmbientOrbitClosureReadP0V9_2039
import FBActualAmbientOrbitClosureReadP1V11_2039
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
set_option autoImplicit false

theorem fbActualOrbit_of_full_ambient2039 {a b r : Nat} {M R B O : Type} [Fintype M] [Fintype R] [Fintype B] [Fintype O] [DecidableEq M] [DecidableEq O] :
    ∀     (ax:M⊕R≃Fin a) (bx:M⊕B≃Fin b) (tag:M⊕O≃Fin r) (e:(Fin a × Fin b)≃(Fin r ⊕ Fin (a*b-r)))
    (X:O→Fin a→ℂ) (Y:O→Fin b→ℂ),
    (Function.Surjective (ambientRadial (fbRadialX ax tag X) (fbRadialY bx tag Y)).mulVec) →
    (Function.Surjective (ambientPhysicalMatrix X Y (fbRadialX ax tag X) (fbRadialY bx tag Y)
      (physicalFreeCell ax bx) (physicalPrivateCell ax bx) (physicalOwnerA ax) (physicalOwnerB bx)).mulVec) →
    QRActualOrbitRecords2039 (a:=a) (b:=b) (R:=R) (B:=B) (fbTagMark tag) := by
  intro ax bx tag e X Y rad onto
  let Rad:Matrix (Fin r) (Fin a × Fin b) ℂ:=ambientRadial (fbRadialX ax tag X) (fbRadialY bx tag Y)
  obtain ⟨L,C0,F0,hL,hC,hF,hFC⟩:=actual_base_completion Rad rad e
  have surF:Function.Surjective F0.mulVec:=Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨C0,hFC⟩
  let base:(PhysicalRecord M R B)×(Fin (a*b-r))→ℂ:=fun ju=>F0 ju.2 (physicalRecordCell ax bx ju.1)
  apply fbActualOrbit_of_affineData2039 (fbTagMark tag) e base
  intro s0
  let s:Matrix (Fin (a*b-r)) (PhysicalRecord M R B) ℂ:=fun u j=>s0 (j,u)
  obtain ⟨G,l,gFixed,gRec,gRad⟩:=actual_physical_record_slope ax bx X Y
      (fbRadialX ax tag X) (fbRadialY bx tag Y) F0 hF surF onto s
  let D:=fbActualAffineData ax bx tag e X Y C0 F0 G l
  -- Use the previously checked reindexed products directly with the actual readbacks.
  have prodRad (T:Type) (A:Matrix T (Fin a × Fin b) ℂ) (i:T) (j:Fin r):
      ((A.submatrix id e.symm)*D.M0) i (.inl j)=(A*Rad.transpose) i j := by
    exact fbProductActualReindexed e A D.M0 i (.inl j) _
      (fun v=>fbActualAffineData_M0_rad ax bx tag e X Y C0 F0 G l v j)
  have prodComp (T:Type) (A:Matrix T (Fin a × Fin b) ℂ) (i:T) (j:Fin (a*b-r)):
      ((A.submatrix id e.symm)*D.M0) i (.inr j)=(A*C0) i j := by
    exact fbProductActualReindexed e A D.M0 i (.inr j) _
      (fun v=>fbActualAffineData_M0_comp ax bx tag e X Y C0 F0 G l v j)
  let Q : Matrix (Fin r ⊕ Fin (a*b-r)) (Fin r ⊕ Fin (a*b-r)) ℂ :=
    fun y x=>match y with
    | .inl i=>L i (e.symm x)
    | .inr i=>F0 i (e.symm x)
  have inv:Q*D.M0=1 := by
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · change ((L.submatrix id e.symm)*D.M0) i (.inl j)=_
      rw [prodRad,hL];simp [Matrix.one_apply]
    · change ((L.submatrix id e.symm)*D.M0) i (.inr j)=_
      rw [prodComp,hC];simp [Matrix.one_apply]
    · change ((F0.submatrix id e.symm)*D.M0) i (.inl j)=_
      rw [prodRad,hF];simp [Matrix.one_apply]
    · change ((F0.submatrix id e.symm)*D.M0) i (.inr j)=_
      rw [prodComp,hFC];simp [Matrix.one_apply]
  have md:D.M0.det≠0 := by
    intro h
    have t:=congrArg Matrix.det inv
    rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at t
    exact zero_ne_one t
  have h0:∀ u j,(D.F0*D.M0) u (.inl j)=0 := by
    intro u j
    change ((F0.submatrix id e.symm)*D.M0) u (.inl j)=0
    rw [prodRad,hF];rfl
  have hcomp:((D.F0*D.M0).submatrix id Sum.inr)=1 := by
    apply Matrix.ext
    intro i j
    change ((F0.submatrix id e.symm)*D.M0) i (.inr j)=(1:Matrix (Fin (a*b-r)) (Fin (a*b-r)) ℂ) i j
    rw [prodComp,hFC]
  have hd:((D.F0*D.M0).submatrix id Sum.inr).det≠0 := by
    rw [hcomp,Matrix.det_one];exact one_ne_zero
  refine ⟨D,md,hd,h0,?_,?_,?_⟩
  · intro u j
    -- Every true mark is fixed and every true ordinary product obeys the
    -- solved physical derivative. Use the actual label bijection.
    obtain ⟨j0,rfl⟩:=tag.surjective j
    change ((G.submatrix id e.symm)*D.M0) u (.inl (tag j0))+
      ((F0.submatrix id e.symm)*D.M1) u (.inl (tag j0))=0
    rcases j0 with i|o
    · have m0 (v:(Fin a × Fin b)):D.M0 (e v) (.inl (tag (.inl i)))=
          if v=physicalFixedCell ax bx i then 1 else 0 := by
        rw [fbActualAffineData_M0_rad]
        by_cases ha:v.1=ax (.inl i) <;> by_cases hb:v.2=bx (.inl i) <;>
          simp [ambientRadial,fbRadialX,fbRadialY,physicalFixedCell,physicalCellEquiv,physicalCellCore,Prod.ext_iff,ha,hb]
      rw [fbProductCoordinateCell e G D.M0 u _ _ m0,
        fbProductActualReindexed e F0 D.M1 u _ (fun _=>0) (fbActualAffineData_M1_fixed ax bx tag e X Y C0 F0 G l · i)]
      simp [gFixed]
    · have m0 (v:(Fin a × Fin b)):D.M0 (e v) (.inl (tag (.inr o)))=X o v.1*Y o v.2 := by
        rw [fbActualAffineData_M0_rad]
        simp [ambientRadial,fbRadialX,fbRadialY]
      rw [fbProductActualReindexed e G D.M0 u _ _ m0,
        fbProductActualReindexed e F0 D.M1 u _ _ (fun v=>fbActualAffineData_M1_ord ax bx tag e X Y C0 F0 G l v o)]
      exact congrArg (fun A:Matrix (Fin (a*b-r)) O ℂ=>A u o) gRad
  · intro j u
    change ((F0.submatrix id e.symm)*D.P0) u j=base (j,u)
    exact fbProductCoordinateCell e F0 D.P0 u j (physicalRecordCell ax bx j)
      (fun v=>fbActualAffineData_P0 ax bx tag e X Y C0 F0 G l v j)
  · intro j u
    change ((F0.submatrix id e.symm)*D.P1) u j+((G.submatrix id e.symm)*D.P0) u j=s u j
    rw [fbProductCoordinateCell e G D.P0 u j (physicalRecordCell ax bx j)
      (fun v=>fbActualAffineData_P0 ax bx tag e X Y C0 F0 G l v j),
      fbProductActualReindexed e F0 D.P1 u j _ (fun v=>fbActualAffineData_P1 ax bx tag e X Y C0 F0 G l v j)]
    change (F0*negativePrivateMotion ax bx l) u j+G u (physicalRecordCell ax bx j)=s u j
    rw [add_comm]
    exact gRec u j

#check @fbActualOrbit_of_full_ambient2039
#print axioms fbActualOrbit_of_full_ambient2039
end RectangularH3.PaperPencil
