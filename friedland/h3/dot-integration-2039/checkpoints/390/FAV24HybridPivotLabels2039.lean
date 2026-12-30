import FAV24HybridPlacementMass2039

namespace RectangularH3.FA2039S
noncomputable section
variable {a r ell : ℕ} {U I H : Type*} [Fintype U]
variable {eval : U→Fin r} {dest : U→Fin a} {g : Fin a}

/-- Actual private pivot label interface for normal transfer subtype
plus special deleted directed pairs. Every correction source pivot is
in the SAME real group as its eval, distinct from eval. Injectivity at
one eval is a literal label fact (normal local selection or directed
pair uniqueness), not a rank condition. -/
structure HybridPivotData2039 (P : HybridPlacement2039 (ell:=ell) (I:=I) eval dest g)
    (owner : Fin r→Fin a) (group : Fin r→H) where
  pivot : U→Fin r
  pivotOwner : ∀u,owner (pivot u)=owner (eval u)
  pivotGroup : ∀u,group (pivot u)=group (eval u)
  pivotNotEval : ∀u,pivot u≠eval u
  pivotAtEvalInj : ∀u v,eval u=eval v→pivot u=pivot v→u=v
  onePerGroupSeat : ∀x y:I,P.reserved x=true→P.reserved y=true→
    group (P.placed x)=group (P.placed y)→P.seat x=P.seat y→x=y
  reservedVsFiller : ∀x y:I,P.reserved x=true→P.reserved y=false→
    group (P.placed x)≠group (P.placed y)

namespace HybridPivotData2039
variable {P : HybridPlacement2039 (ell:=ell) (I:=I) eval dest g}
variable {owner : Fin r→Fin a} {group : Fin r→H} (D : HybridPivotData2039 P owner group)

def rowPivot (o : Fin a) (s : Fin ell) : P.Rows owner o s→Fin r
  | .inl x => P.placed x.val
  | .inr u => D.pivot u.val

theorem rowPivot_owner (o : Fin a) (s : Fin ell) (x : P.Rows owner o s) :
    owner (D.rowPivot o s x)=o := by
  rcases x with x|u
  · exact x.2.1
  · exact (D.pivotOwner u.val).trans u.2.1

theorem ordinary_arm_ne (o : Fin a) (s : Fin ell)
    (x : {x:I//owner (P.placed x)=o ∧ P.seat x=s})
    (u : {u:U//owner (eval u)=o ∧ dest u=g ∧ ∃z:I,P.reserved z=true ∧ P.placed z=eval u ∧ P.seat z=s}) :
    P.placed x.val≠D.pivot u.val := by
  intro heq
  obtain ⟨z,hz,he,hs⟩ := u.2.2.2
  have hg : group (P.placed x.val)=group (P.placed z) := by
    rw [heq,D.pivotGroup,←he]
  by_cases hx:P.reserved x.val=true
  · have eq := D.onePerGroupSeat x.val z hx hz hg (x.2.2.trans hs.symm)
    have ev : P.placed x.val=eval u.val := (congrArg P.placed eq).trans he
    exact D.pivotNotEval u.val (heq.symm.trans ev)
  · have hf:P.reserved x.val=false := by cases h:P.reserved x.val <;> simp_all
    exact D.reservedVsFiller z x.val hz hf hg.symm

theorem rowPivot_inj (o : Fin a) (s : Fin ell) : Function.Injective (D.rowPivot o s) := by
  intro x y h
  rcases x with x|u <;> rcases y with y|v
  · exact congrArg Sum.inl (Subtype.ext (P.placed.injective h))
  · exact False.elim (D.ordinary_arm_ne o s x v h)
  · exact False.elim (D.ordinary_arm_ne o s y u h.symm)
  · obtain ⟨x,hx,ex,sx⟩ := u.2.2.2
    obtain ⟨y,hy,ey,sy⟩ := v.2.2.2
    have hp : D.pivot u.val=D.pivot v.val := h
    have hg : group (P.placed x)=group (P.placed y) := by
      rw [ex,ey,←D.pivotGroup u.val,←D.pivotGroup v.val,hp]
    have eq := D.onePerGroupSeat x y hx hy hg (sx.trans sy.symm)
    have ev : eval u.val=eval v.val := ex.symm.trans ((congrArg P.placed eq).trans ey)
    exact congrArg Sum.inr (Subtype.ext (D.pivotAtEvalInj u.val v.val ev hp))

#print axioms rowPivot_owner
#print axioms rowPivot_inj
end HybridPivotData2039
end
end RectangularH3.FA2039S
