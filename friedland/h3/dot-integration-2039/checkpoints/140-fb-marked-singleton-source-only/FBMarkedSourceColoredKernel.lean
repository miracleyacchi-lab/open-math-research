import FBVariableGroupKernel

/- Distinct marked width-four sender, real nonmarked colors.  Each actual
   color uses the SAME physical tail-coordinate set but independent true
   ordinary labels. The free product columns are exactly (tail,color);
   hence the kernels split by actual source B color. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K C G:Type*} [CommRing K] [Fintype C] [Fintype G]
variable (P:G→Type*) [∀g,Fintype (P g)]

abbrev ColoredGroupRow := C×VarGroupRow P
abbrev ColoredGroupTarget := C×G
abbrev ColoredFreeCell := VarGroupTail P×C

noncomputable def coloredGroupJ : Matrix (ColoredGroupTarget (C:=C) (G:=G)) (ColoredGroupRow (C:=C) P) K:=
  fun cg cr=>if cg.1=cr.1 then varGroupJ P cg.2 cr.2 else 0

noncomputable def coloredGroupA : Matrix (ColoredGroupRow (C:=C) P) (ColoredFreeCell (C:=C) P) K:=
  fun cr tc=>if cr.1=tc.2 then varGroupA P cr.2 tc.1 else 0

/-- Every actual row-group normal reads only its own real color. -/
theorem coloredGroupJ_eval (z:ColoredGroupRow (C:=C) P→K) (cg:ColoredGroupTarget (C:=C) (G:=G)) :
  (coloredGroupJ (K:=K) P).mulVec z cg=(varGroupJ P).mulVec (fun r=>z (cg.1,r)) cg.2 := by
  classical
  change (∑ cr:C×VarGroupRow P,(if cg.1=cr.1 then varGroupJ P cg.2 cr.2 else 0)*z cr)=_
  rw [Fintype.sum_prod_type,Finset.sum_eq_single cg.1]
  · simp [Matrix.mulVec,dotProduct]
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- The actual free matrix's color decomposition is exact, no fusion of
    source labels across the three physical B columns. -/
theorem coloredGroupA_eval (v:ColoredFreeCell (C:=C) P→K) (cr:ColoredGroupRow (C:=C) P) :
  (coloredGroupA (K:=K) P).mulVec v cr=(varGroupA P).mulVec (fun t=>v (t,cr.1)) cr.2 := by
  classical
  change (∑ tc:VarGroupTail P×C,(if cr.1=tc.2 then varGroupA P cr.2 tc.1 else 0)*v tc)=_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single cr.1]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

/-- True total free-source span is exactly the direct color-group kernel.
    This is a symbolic actual matrix proof for arbitrary group sizes. -/
theorem coloredGroup_kernel (z:ColoredGroupRow (C:=C) P→K) (hz:(coloredGroupJ P).mulVec z=0) :
  ∃v:ColoredFreeCell (C:=C) P→K,(coloredGroupA P).mulVec v=z := by
  classical
  have h (c:C):(varGroupJ P).mulVec (fun r=>z (c,r))=0 := by
    funext g
    have e:=congrFun hz (c,g)
    rw [coloredGroupJ_eval] at e
    exact e
  choose v hv using fun c:C=>varGroup_kernel P (fun r=>z (c,r)) (h c)
  refine ⟨fun tc=>v tc.2 tc.1,?_⟩
  funext cr
  rw [coloredGroupA_eval]
  exact congrFun (hv cr.1) cr.2

#print axioms coloredGroupJ_eval
#print axioms coloredGroupA_eval
#print axioms coloredGroup_kernel
end RectangularH3.FBOriginalV24
