import FAV24HybridPivotLabels2039
import FAV24SlotRecipes2039

namespace RectangularH3.FA2039S
noncomputable section
variable {a r ell : ℕ} {U I H : Type*} [Fintype U]
variable {eval : U→Fin r} {dest : U→Fin a} {g : Fin a}
variable {P : HybridPlacement2039 (ell:=ell) (I:=I) eval dest g}
variable {owner : Fin r→Fin a} {group : Fin r→H}

namespace HybridPivotData2039
variable (D : HybridPivotData2039 P owner group)

def rowEval (_D : HybridPivotData2039 P owner group) (o : Fin a) (s : Fin ell) : P.Rows owner o s→Fin r
  | .inl x => P.placed x.val
  | .inr u => eval u.val

theorem rowPivot_group (o : Fin a) (s : Fin ell) (x : P.Rows owner o s) :
    group (D.rowPivot o s x)=group (D.rowEval o s x) := by
  rcases x with x|u
  · rfl
  · exact D.pivotGroup u.val

theorem rowPlacedExists (o : Fin a) (s : Fin ell) (x : P.Rows owner o s) :
    ∃v:I,P.placed v=D.rowEval o s x ∧ P.seat v=s := by
  rcases x with x|u
  · exact ⟨x.val,rfl,x.2.2⟩
  · obtain ⟨v,_,he,hs⟩ := u.2.2.2
    exact ⟨v,he,hs⟩

/-- Exact extension of normal recipe compatibility to actual hybrid
rows. A normal kernel's mask lives only in its true group. If another
row pivot lies in that mask, its eval must be in the same real group
and the same seat, hence the SAME reserved eval label. The original
normal local compatible row proof can then be used without any new
rank assumption. Special rows are singleton recipes, so only this
finite cross-group argument is new. -/
theorem rowCompatible {m k d : ℕ} (o : Fin a) (s : Fin ell) (mark : Fin m→Fin r)
    (recipe : P.Rows owner o s→SlotRecipe2039 m k d)
    (pivotRead : ∀x,mark (recipe x).pivot=D.rowPivot o s x)
    (sameEval : ∀x y,D.rowEval o s x=D.rowEval o s y→(recipe x).compatible (recipe y).pivot)
    (kernelGroup : ∀x (e:Fin k⊕Fin d≃Fin m) (j:Fin d) mask,
      recipe x=.kernel e j mask→∀t,mask t=true→group (mark t)=group (D.rowEval o s x))
    (kernelReserved : ∀x (e:Fin k⊕Fin d≃Fin m) (j:Fin d) mask,
      recipe x=.kernel e j mask→∃v:I,P.reserved v=true ∧ P.placed v=D.rowEval o s x ∧ P.seat v=s) :
    ∀x y,(recipe x).compatible (recipe y).pivot := by
  intro x y
  cases hr:recipe x with
  | single z =>
    rw [hr]
    trivial
  | kernel e j mask =>
    have hs := sameEval x x rfl
    rw [hr] at hs
    have own : mask (e (.inr j))=true := hs.1
    by_cases hm:mask (recipe y).pivot=true
    · have hg : group (D.rowEval o s y)=group (D.rowEval o s x) := by
        rw [←D.rowPivot_group o s y,←pivotRead y]
        exact kernelGroup x e j mask hr _ hm
      obtain ⟨u,hu,hue,hus⟩ := kernelReserved x e j mask hr
      obtain ⟨v,hve,hvs⟩ := D.rowPlacedExists o s y
      have hgroup : group (P.placed u)=group (P.placed v) := by
        rw [hue,hve]
        exact hg.symm
      by_cases hv:P.reserved v=true
      · have eq := D.onePerGroupSeat u v hu hv hgroup (hus.trans hvs.symm)
        have ev := hue.symm.trans ((congrArg P.placed eq).trans hve)
        exact sameEval x y ev
      · have hf:P.reserved v=false := by cases h:P.reserved v <;> simp_all
        exact False.elim (D.reservedVsFiller u v hu hf hgroup)
    · rw [hr]
      exact ⟨own,fun h=>False.elim (hm h)⟩

#print axioms rowEval
#print axioms rowPivot_group
#print axioms rowPlacedExists
#print axioms rowCompatible
end HybridPivotData2039
end
end RectangularH3.FA2039S
