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
  classical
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
  -- Match the actual completed frame, in the SAME ambient equivalence.
  let Mbase : Matrix (Fin r ⊕ Fin (a*b-r)) (Fin r ⊕ Fin (a*b-r)) ℂ := fun x y=>match y with
    | .inl z=>Rad z (e.symm x)
    | .inr j=>C0 (e.symm x) j
  have mEq:D.M0=Mbase := by
    apply Matrix.ext
    intro x y
    rcases y with y|y
    · have h := fbActualAffineData_M0_rad ax bx tag e X Y C0 F0 G l (e.symm x) y
      change D.M0 (e (e.symm x)) (.inl y)=Rad y (e.symm x) at h
      simpa only [Equiv.apply_symm_apply] using h
    · have h := fbActualAffineData_M0_comp ax bx tag e X Y C0 F0 G l (e.symm x) y
      change D.M0 (e (e.symm x)) (.inr y)=C0 (e.symm x) y at h
      simpa only [Equiv.apply_symm_apply] using h
  have baseFrame:=actual_base_completion_det e Rad L C0 F0 hL hC hF hFC
  change Mbase.det≠0 ∧ (∀ u j,((F0.submatrix id e.symm)*Mbase) u (.inl j)=0) ∧
    ((F0.submatrix id e.symm)*Mbase).submatrix id Sum.inr=1 at baseFrame
  have md:D.M0.det≠0:=by rw [mEq];exact baseFrame.1
  have h0:∀ u j,(D.F0*D.M0) u (.inl j)=0 := by
    intro u j
    change ((F0.submatrix id e.symm)*D.M0) u (.inl j)=0
    rw [mEq]
    exact baseFrame.2.1 u j
  have hd:((D.F0*D.M0).submatrix id Sum.inr).det≠0 := by
    change (((F0.submatrix id e.symm)*D.M0).submatrix id Sum.inr).det≠0
    rw [mEq,baseFrame.2.2,Matrix.det_one]
    exact one_ne_zero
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
