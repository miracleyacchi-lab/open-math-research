import FBActualAmbientOrbitClosure2039

/- Final exact source-only implication: ONE actual common ambient onto
   matrix and FULL true radial rank suffice for the original numerical
   all-q orbit. The physical affine chart is constructed from the real
   coordinate partition and actual solved velocities at the SAME base.
   Remaining factual burden is the local witness/common-open input, not
   an assumed arbitrary raw bank or an assumed dominant conormal chart. -/
namespace RectangularH3.PaperPencil
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section
set_option Elab.async false

/-- A matrix product in actual reindexed ambient coordinates is the SAME
    sum over the original Cartesian coordinates. -/
theorem fbProductActualReindexed {U W E J:Type*} [Fintype U] [Fintype W]
    (e:U≃W) (Q:Matrix E U ℂ) (M:Matrix W J ℂ) (i:E) (j:J) (f:U→ℂ)
    (h:∀ u,M (e u) j=f u):
    (Q.submatrix id e.symm*M) i j=∑ u:U,Q i u*f u := by
  change (∑ w:W,Q i (e.symm w)*M w j)=_
  rw [←Equiv.sum_comp e (fun w=>Q i (e.symm w)*M w j)]
  simp only [Equiv.symm_apply_apply,h]

/-- In particular the literal coordinate representative column is just
    evaluation of that one original Cartesian cell. -/
theorem fbProductCoordinateCell {U W E J:Type*} [Fintype U] [Fintype W] [DecidableEq U]
    (e:U≃W) (Q:Matrix E U ℂ) (M:Matrix W J ℂ) (i:E) (j:J) (cell:U)
    (h:∀u,M (e u) j=if u=cell then 1 else 0):
    (Q.submatrix id e.symm*M) i j=Q i cell := by
  rw [fbProductActualReindexed e Q M i j _ h,Finset.sum_eq_single cell]
  · simp
  · intro u _ ne;simp [ne]
  · simp

section Actual
variable {a b r:Nat} {M R B O:Type}
variable [Fintype M] [Fintype R] [Fintype B] [Fintype O] [DecidableEq M]
local notation "U" => Fin a×Fin b
local notation "E" => Fin (a*b-r)
local notation "W" => Fin r⊕E
local notation "J" => PhysicalRecord M R B
local notation "P" => PhysicalPrivate M R B
local notation "H" => AmbientDirection O (Fin a) (Fin b) P

/-- Exact original numerical orbit from the actual common ambient matrix.
    The mark map uses precisely the fixed marked diagonal products of
    the chosen original coordinate chart, and the remaining labels are
    the actual ordinary source labels. -/
theorem fbActualOrbit_of_full_ambient2039
    (ax:M⊕R≃Fin a) (bx:M⊕B≃Fin b) (tag:M⊕O≃Fin r) (e:U≃W)
    (X:O→Fin a→ℂ) (Y:O→Fin b→ℂ)
    (rad:Function.Surjective (ambientRadial (fbRadialX ax tag X) (fbRadialY bx tag Y)).mulVec)
    (onto:Function.Surjective (ambientPhysicalMatrix X Y (fbRadialX ax tag X) (fbRadialY bx tag Y)
      (physicalFreeCell ax bx) (physicalPrivateCell ax bx) (physicalOwnerA ax) (physicalOwnerB bx)).mulVec) :
    QRActualOrbitRecords2039 (a:=a) (b:=b) (R:=R) (B:=B) (fbTagMark tag) := by
  classical
  let Rad:Matrix (Fin r) U ℂ:=ambientRadial (fbRadialX ax tag X) (fbRadialY bx tag Y)
  obtain ⟨L,C0,F0,hL,hC,hF,hFC⟩:=actual_base_completion Rad rad e
  have surF:Function.Surjective F0.mulVec:=Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨C0,hFC⟩
  let base:J×E→ℂ:=fun ju=>F0 ju.2 (physicalRecordCell ax bx ju.1)
  apply fbActualOrbit_of_affineData2039 (fbTagMark tag) e base
  intro s0
  let s:Matrix E J ℂ:=fun u j=>s0 (j,u)
  obtain ⟨G,l,gFixed,gRec,gRad⟩:=actual_physical_record_slope ax bx X Y
      (fbRadialX ax tag X) (fbRadialY bx tag Y) F0 hF surF onto s
  let D:=fbActualAffineData ax bx tag e X Y C0 F0 G l
  -- Match the actual completed frame, in the SAME ambient equivalence.
  have mEq:D.M0=(fun (x:W) (y:W)=>match y with
    | .inl r=>Rad r (e.symm x)
    | .inr j=>C0 (e.symm x) j) := by
    ext x y
    have ex:e (e.symm x)=x:=e.apply_symm_apply x
    rcases y with y|y
    · rw [←ex]
      exact fbActualAffineData_M0_rad ax bx tag e X Y C0 F0 G l (e.symm x) y
    · rw [←ex]
      exact fbActualAffineData_M0_comp ax bx tag e X Y C0 F0 G l (e.symm x) y
  have baseFrame:=actual_base_completion_det e Rad L C0 F0 hL hC hF hFC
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
    · have m0 (v:U):D.M0 (e v) (.inl (tag (.inl i)))=
          if v=physicalFixedCell ax bx i then 1 else 0 := by
        rw [fbActualAffineData_M0_rad]
        by_cases ha:v.1=ax (.inl i) <;> by_cases hb:v.2=bx (.inl i) <;>
          simp [ambientRadial,fbRadialX,fbRadialY,physicalFixedCell,physicalCellEquiv,physicalCellCore,Prod.ext_iff,ha,hb]
      rw [fbProductCoordinateCell e G D.M0 u _ _ m0,
        fbProductActualReindexed e F0 D.M1 u _ (fun _=>0) (fbActualAffineData_M1_fixed ax bx tag e X Y C0 F0 G l · i)]
      simp [gFixed]
    · have m0 (v:U):D.M0 (e v) (.inl (tag (.inr o)))=X o v.1*Y o v.2 := by
        rw [fbActualAffineData_M0_rad]
        simp [ambientRadial,fbRadialX,fbRadialY]
      rw [fbProductActualReindexed e G D.M0 u _ _ m0,
        fbProductActualReindexed e F0 D.M1 u _ _ (fun v=>fbActualAffineData_M1_ord ax bx tag e X Y C0 F0 G l v o)]
      exact congrArg (fun A:Matrix E O ℂ=>A u o) gRad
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
end Actual

#print axioms fbProductActualReindexed
#print axioms fbProductCoordinateCell
#print axioms fbActualOrbit_of_full_ambient2039
end
end RectangularH3.PaperPencil
