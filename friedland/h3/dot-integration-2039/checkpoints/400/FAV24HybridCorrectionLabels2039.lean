import FAV24SpecialClassRates2039
import FAV24HybridPivotLabels2039

namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {H : Type*} [Fintype H] [DecidableEq H]
variable {D : OwnerSystem2039 a b r} (C : SpecialClassData2039 D H)

namespace SpecialClassData2039
/-- Every actual ordinary cofactor and every true deleted directed
special pair indexes exactly one correction. No duplicated owner or
evaluation label is created by the hybrid construction. -/
abbrev HybridIndex := C.rates.Normal⊕(C.ordered c).S

def hybridEval : C.HybridIndex (c:=c)→Fin r
  | .inl p => D.evalMark p.val
  | .inr p => D.u p.val

def hybridDest : C.HybridIndex (c:=c)→Fin a
  | .inl p => D.dest p.val
  | .inr p => (C.ordered c).dest p

def hybridPivot : C.HybridIndex (c:=c)→Fin r
  | .inl p => D.source p.val
  | .inr p => D.l p.val

theorem hybridOwner (u : C.HybridIndex (c:=c)) : D.owner (C.hybridPivot u)=D.owner (C.hybridEval u) := by
  rcases u with p|p
  · exact D.sourceSame p.val
  · exact p.val.2

theorem hybridGroup (u : C.HybridIndex (c:=c)) : C.group (C.hybridPivot u)=C.group (C.hybridEval u) := by
  rcases u with p|p
  · have eq : D.group (D.source p.val)=D.group p.val.1 := by
      rw [D.source_groupMark,D.group_mark]
      rfl
    exact (C.normalGroup _ _ p.2 eq).2
  · exact (C.deletedRead p.val p.2).2.2.1

theorem hybridNotEval (u : C.HybridIndex (c:=c)) : C.hybridPivot u≠C.hybridEval u := by
  rcases u with p|p
  · exact D.sourceNotEval p.val
  · exact (C.ordered c).deletedNe p.val p.2

/-- Exact injection of the actual source label at a fixed evaluation in
one old normal packet. The original d chosen coordinates are distinct. -/
theorem normalSourceAtEval (p q : D.Transfer) (he:p.1=q.1) (hp:D.source p=D.source q) : p=q := by
  rcases p with ⟨u,i⟩
  rcases q with ⟨v,j⟩
  change u=v at he
  subst v
  have hpos : D.pickPos (⟨u,i⟩ : D.Transfer)=D.pickPos (⟨u,j⟩ : D.Transfer) :=
    eq_of_heq (Sigma.mk.inj_iff.mp (D.labels.injective hp)).2
  have hij : i=j := ((D.partitions (D.owner u)).chosen (D.groupPos u).1 (D.groupPos u).2).injective hpos
  exact congrArg (Sigma.mk u) hij

theorem hybridPivotAtEval (x y : C.HybridIndex (c:=c))
    (ev:C.hybridEval x=C.hybridEval y) (piv:C.hybridPivot x=C.hybridPivot y) : x=y := by
  rcases x with p|p <;> rcases y with q|q
  · exact congrArg Sum.inl (Subtype.ext (C.normalSourceAtEval p.val q.val ev piv))
  · have hn : C.normal p.val.1=true := p.2
    have hs := C.disjoint (D.u q.val) (C.deletedRead q.val q.2).2.1
    change p.val.1=D.u q.val at ev
    rw [ev,hs] at hn
    contradiction
  · have hn : C.normal q.val.1=true := q.2
    have hs := C.disjoint (D.u p.val) (C.deletedRead p.val p.2).2.1
    change D.u p.val=q.val.1 at ev
    rw [←ev,hs] at hn
    contradiction
  · have e : p.val=q.val := Subtype.ext (Prod.ext piv ev)
    exact congrArg Sum.inr (Subtype.ext e)

/-- Whole true-group reservation now implies actual hybrid pivot
injectivity; the only premises are literal physical placement gates. -/
def hybridPivots {g : Fin a} {ell : ℕ} {I : Type*}
    (P : HybridPlacement2039 (ell:=ell) (I:=I) (C.hybridEval (c:=c)) (C.hybridDest (c:=c)) g)
    (one : ∀x y:I,P.reserved x=true→P.reserved y=true→C.group (P.placed x)=C.group (P.placed y)→P.seat x=P.seat y→x=y)
    (apart : ∀x y:I,P.reserved x=true→P.reserved y=false→C.group (P.placed x)≠C.group (P.placed y)) :
    HybridPivotData2039 P D.owner C.group where
  pivot := C.hybridPivot
  pivotOwner := C.hybridOwner
  pivotGroup := C.hybridGroup
  pivotNotEval := C.hybridNotEval
  pivotAtEvalInj := C.hybridPivotAtEval
  onePerGroupSeat := one
  reservedVsFiller := apart

#print axioms normalSourceAtEval
#print axioms hybridPivotAtEval
#print axioms hybridPivots
end SpecialClassData2039
end
end RectangularH3.FA2039S
