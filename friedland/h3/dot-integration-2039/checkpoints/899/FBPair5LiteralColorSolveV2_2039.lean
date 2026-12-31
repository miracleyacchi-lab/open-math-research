import FBMarkedSingletonPartitionsV3_2039
import FBVariableGroupKernelV5_2039

/- Exact symbolic per-color solve for the original marked sender hard
   singleton pair5. Every ordinary projected vector is the indicator of
   its actual equality class. The only extra scalar in each first color
   is the true owner0 tail×marked-column0 arm in group5. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators
variable {K:Type*} [CommRing K]

/-- General split of one designated ordinary label from its actual
    nonbase labels. No numeric rank or choice of fictitious labels. -/
noncomputable def actualClassSplit {C:Type*} (base:C):{x:C // x≠base}⊕Unit≃C:=by
  classical
  refine Equiv.ofBijective (Sum.elim Subtype.val (fun _=>base)) ?_
  constructor
  · rintro (x|u) (y|v) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (x.property h)
    · exact False.elim (y.property h.symm)
    · cases u;cases v;rfl
  · intro x
    by_cases h:x=base
    · exact ⟨.inr (),h.symm⟩
    · exact ⟨.inl ⟨x,h⟩,rfl⟩

def pair5BaseClass (g:Fin 5):Pair5Class g:=⟨0,by fin_cases g <;> decide +kernel⟩
def pair5ThirdBaseClass (g:Fin 4):Pair5ThirdClass g:=⟨0,by fin_cases g <;> decide +kernel⟩
abbrev Pair5Nonbase (g:Fin 5):={x:Pair5Class g // x≠pair5BaseClass g}
abbrev Pair5ThirdNonbase (g:Fin 4):={x:Pair5ThirdClass g // x≠pair5ThirdBaseClass g}

noncomputable def pair5ReadClass (l:VarGroupRow Pair5Nonbase):Fin 6:=
  (actualClassSplit (pair5BaseClass l.1) l.2).val
noncomputable def pair5ReadThirdClass (l:VarGroupRow Pair5ThirdNonbase):Fin 6:=
  (actualClassSplit (pair5ThirdBaseClass l.1) l.2).val

-- Literal cardinality only: actual groups of sizes (4,5,5,5,5) and
-- (5,6,6,6), with precisely one designated base label per group.
theorem pair5_tail_count:Fintype.card (VarGroupTail Pair5Nonbase)=19:=by decide +kernel
theorem pair5_third_tail_count:Fintype.card (VarGroupTail Pair5ThirdNonbase)=19:=by decide +kernel
theorem pair5_row_count:Fintype.card (VarGroupRow Pair5Nonbase)=24:=by decide +kernel
theorem pair5_third_row_count:Fintype.card (VarGroupRow Pair5ThirdNonbase)=23:=by decide +kernel

/-- Every true class indicator is present precisely once in a group. -/
theorem pair5_actual_class_sum (R:Fin 5→Fin 6→K) (g:Fin 5) (i:Fin 6) :
    (∑l:VarGroupRow Pair5Nonbase,
      pair5Residual R l.1 (pair5ReadClass l)*
        (if g=l.1 ∧ pair5Rep g i=pair5ReadClass l then 1 else 0))=pair5Residual R g i := by
  classical
  rw [Fintype.sum_sigma,Finset.sum_eq_single g]
  · have z:=Equiv.sum_comp (actualClassSplit (pair5BaseClass g))
      (fun j:Pair5Class g=>pair5Residual R g j.val*(if pair5Rep g i=j.val then 1 else 0))
    simpa only [pair5ReadClass,eq_self,true_and,pair5_ordinary_class_solve] using z
  · intro j _ hj
    have ne:g≠j:=Ne.symm hj
    simp [ne]
  · simp

theorem pair5_third_actual_class_sum (R:Fin 4→Fin 6→K) (g:Fin 4) (i:Fin 6) :
    (∑l:VarGroupRow Pair5ThirdNonbase,
      pair5ThirdResidual R l.1 (pair5ReadThirdClass l)*
        (if g=l.1 ∧ pair5ThirdRep g i=pair5ReadThirdClass l then 1 else 0))=pair5ThirdResidual R g i := by
  classical
  rw [Fintype.sum_sigma,Finset.sum_eq_single g]
  · have z:=Equiv.sum_comp (actualClassSplit (pair5ThirdBaseClass g))
      (fun j:Pair5ThirdClass g=>pair5ThirdResidual R g j.val*(if pair5ThirdRep g i=j.val then 1 else 0))
    simpa only [pair5ReadThirdClass,eq_self,true_and,pair5_third_ordinary_class_solve] using z
  · intro j _ hj
    have ne:g≠j:=Ne.symm hj
    simp [ne]
  · simp

/-- Full first-color projected solve: actual ordinary source label,
    constant vector across groups from true marked-row×color private arms,
    and ONE true owner0 tail×marked-column0 extra at group5. -/
theorem pair5_color_projected_exact (R:Fin 5→Fin 6→K) :
    ∃ (ordinary:VarGroupRow Pair5Nonbase→K) (priv:Fin 6→K) (extra:K),
    ∀ g i,(∑l:VarGroupRow Pair5Nonbase,ordinary l*
      (if g=l.1 ∧ pair5Rep g i=pair5ReadClass l then 1 else 0))+
      priv i+(if g=4 ∧ i=0 then extra else 0)=R g i := by
  classical
  refine ⟨fun l=>pair5Residual R l.1 (pair5ReadClass l),pair5Private R,pair5Extra R,?_⟩
  intro g i
  rw [pair5_actual_class_sum]
  unfold pair5Residual
  ring

/-- Third color needs just the two-class difference; no extra correction. -/
theorem pair5_third_projected_exact (R:Fin 4→Fin 6→K) :
    ∃ (ordinary:VarGroupRow Pair5ThirdNonbase→K) (priv:Fin 6→K),
    ∀ g i,(∑l:VarGroupRow Pair5ThirdNonbase,ordinary l*
      (if g=l.1 ∧ pair5ThirdRep g i=pair5ReadThirdClass l then 1 else 0))+
      priv i=R g i := by
  classical
  refine ⟨fun l=>pair5ThirdResidual R l.1 (pair5ReadThirdClass l),pair5ThirdPrivate R,?_⟩
  intro g i
  rw [pair5_third_actual_class_sum]
  unfold pair5ThirdResidual
  ring

/-- Designated actual nonbase label in group5 for each first color. Since
    its true difference-column row evaluates exactly one tail coordinate,
    the two source-color basis relabelings can isolate the extra arms. -/
def pair5DesignatedTail:VarGroupTail Pair5Nonbase:=⟨4,⟨⟨2,by decide +kernel⟩,by decide +kernel⟩⟩

#print axioms pair5_tail_count
#print axioms pair5_third_tail_count
#print axioms pair5_row_count
#print axioms pair5_third_row_count
#print axioms pair5_actual_class_sum
#print axioms pair5_third_actual_class_sum
#print axioms pair5_color_projected_exact
#print axioms pair5_third_projected_exact
end RectangularH3.FBOriginalV24
