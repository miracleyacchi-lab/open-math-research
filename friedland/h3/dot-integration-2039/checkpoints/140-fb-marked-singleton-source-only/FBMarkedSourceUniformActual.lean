import FBMarkedSourceColoredKernel
import FBCoordinateReceiverQuotient
import FBProjectedRankOne
import FBIntegerAugmentation

/- An actual marked-source/unmarked-singleton receiver lemma, using ONLY
   ordinary B velocities.  It applies when every true color group has
   at least one actual label per selected marked receiver coordinate.
   This covers original V.4 pair10/11 without rank sampling. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K C G A E:Type*} [Field K]
variable [Fintype C] [Fintype G] [Fintype A] [Fintype E]
variable (P:G→Type*) [∀g,Fintype (P g)]

abbrev MarkedLocalDirections (C G E:Type*) := (C×G)×E

/-- One actual ordinary label for each receiver direction in each actual
    color group. The chosen label is reused only for its own direction. -/
def coloredSelectedLabel (slot:∀g:G,E↪P g⊕Unit) :
    MarkedLocalDirections C G E↪ColoredGroupRow (C:=C) P where
  toFun j:=(j.1.1,⟨j.1.2,slot j.1.2 j.2⟩)
  inj' := by
    rintro ⟨⟨c,g⟩,i⟩ ⟨⟨c',g'⟩,j⟩ h
    have hc:c=c':=congrArg Prod.fst h
    have hg:g=g':=congrArg (fun z:ColoredGroupRow (C:=C) P=>z.2.1) h
    subst c';subst g'
    have he:slot g i=slot g j:=by simpa using congrArg Prod.snd h
    rw [(slot g).injective he]

noncomputable def coloredMarkedValues (slot:∀g:G,E↪P g⊕Unit) :
    ColoredGroupRow (C:=C) P→E→K :=
  fun l e=>if l=coloredSelectedLabel P slot ((l.1,l.2.1),e) then 1 else 0

/-- True source X factors in original A coordinates: actual free tail
    basis in each color group plus the selected marked coordinate values.
    No arbitrary source normal is assigned. -/
noncomputable def markedUniformSourceX (tail:VarGroupTail P↪A) (sel:E↪A)
    (slot:∀g:G,E↪P g⊕Unit) : ColoredGroupRow (C:=C) P→A→K:=
  fun l=>Function.extend tail (varGroupA P l.2)
    (Function.extend sel (coloredMarkedValues P slot l) (fun _=>0))

theorem markedUniformSource_tail (tail:VarGroupTail P↪A) (sel:E↪A)
    (slot:∀g:G,E↪P g⊕Unit) (l:ColoredGroupRow (C:=C) P) (t:VarGroupTail P) :
    markedUniformSourceX (K:=K) P tail sel slot l (tail t)=varGroupA P l.2 t := by
  unfold markedUniformSourceX
  exact tail.injective.extend_apply _ _ _

theorem markedUniformSource_select (tail:VarGroupTail P↪A) (sel:E↪A)
    (disj:∀ t e,tail t≠sel e) (slot:∀g:G,E↪P g⊕Unit)
    (l:ColoredGroupRow (C:=C) P) (e:E) :
    markedUniformSourceX (K:=K) P tail sel slot l (sel e)=coloredMarkedValues P slot l e := by
  unfold markedUniformSourceX
  rw [Function.extend_apply' _ _ _ (fun ⟨t,h⟩=>disj t e h)]
  exact sel.injective.extend_apply _ _ _

/-- Free coordinates are the actual tail × source B color product.  The
    ordinary Y factors here are literal coordinate products on the true
    nonmarked color, and zero in the source's fixed marked column. -/
theorem markedUniformFree_read (tail:VarGroupTail P↪A) (sel:E↪A)
    (slot:∀g:G,E↪P g⊕Unit) :
    (fun (l:ColoredGroupRow (C:=C) P) (tc:ColoredFreeCell (C:=C) P)=>
       markedUniformSourceX (K:=K) P tail sel slot l (tail tc.1)*(if l.1=tc.2 then 1 else 0))=
      coloredGroupA P := by
  classical
  funext l tc
  rw [markedUniformSource_tail]
  by_cases h:l.1=tc.2 <;> simp [coloredGroupA,h]

/-- Genuine selected ordinary-B correction for the singleton receiver. -/
noncomputable def markedUniformV (slot:∀g:G,E↪P g⊕Unit)
    (j:MarkedLocalDirections C G E) (l:ColoredGroupRow (C:=C) P):K:=
  if l=coloredSelectedLabel P slot j then 1 else 0

noncomputable def markedUniformW (tail:VarGroupTail P↪A) (sel:E↪A)
    (slot:∀g:G,E↪P g⊕Unit) (j:MarkedLocalDirections C G E) : A→K:=
  markedUniformSourceX P tail sel slot (coloredSelectedLabel P slot j)

theorem markedUniformJ_selected (slot:∀g:G,E↪P g⊕Unit)
    (j:MarkedLocalDirections C G E) (cg:C×G) :
    (coloredGroupJ (K:=K) P).mulVec (markedUniformV P slot j) cg = if cg=j.1 then 1 else 0 := by
  classical
  change (∑ l:ColoredGroupRow (C:=C) P,coloredGroupJ P cg l*(if l=coloredSelectedLabel P slot j then 1 else 0))=_
  rw [Finset.sum_eq_single (coloredSelectedLabel P slot j)]
  · rcases j with ⟨⟨c,g⟩,e⟩
    by_cases hc:cg.1=c <;> by_cases hg:cg.2=g
    · have eq:cg=(c,g):=Prod.ext hc hg
      simp [coloredGroupJ,varGroupJ,coloredSelectedLabel,hc,hg,eq]
    · have ne:cg≠(c,g):=fun h=>hg (congrArg Prod.snd h)
      simp [coloredGroupJ,varGroupJ,coloredSelectedLabel,hc,hg,ne]
    · have ne:cg≠(c,g):=fun h=>hc (congrArg Prod.fst h)
      simp [coloredGroupJ,varGroupJ,coloredSelectedLabel,hc,ne]
    · have ne:cg≠(c,g):=fun h=>hc (congrArg Prod.fst h)
      simp [coloredGroupJ,varGroupJ,coloredSelectedLabel,hc,ne]
  · intro l _ hl; simp [hl]
  · simp

theorem markedUniformF_selected (tail:VarGroupTail P↪A) (sel:E↪A)
    (disj:∀t e,tail t≠sel e) (slot:∀g:G,E↪P g⊕Unit)
    (j:MarkedLocalDirections C G E) (e:E) :
    (receiverSelect (K:=K) sel).mulVec (markedUniformW P tail sel slot j) e=if e=j.2 then 1 else 0 := by
  classical
  rw [receiverSelect_mulVec,markedUniformW,markedUniformSource_select P tail sel disj]
  rcases j with ⟨⟨c,g⟩,e0⟩
  change (if coloredSelectedLabel P slot ((c,g),e0)=coloredSelectedLabel P slot ((c,g),e) then 1 else 0)=_
  by_cases h:e=e0
  · subst e0;simp
  · have ne:coloredSelectedLabel P slot ((c,g),e0)≠coloredSelectedLabel P slot ((c,g),e):=by
      intro eq
      exact h (congrArg Prod.snd ((coloredSelectedLabel P slot).injective eq)).symm
    simp [ne,h]

/-- Actual projected ordinary velocity matrix is exactly an identity,
    with one selected real label in each group, in the original axes. -/
theorem markedUniform_projected_onto (tail:VarGroupTail P↪A) (sel:E↪A)
    (disj:∀t e,tail t≠sel e) (slot:∀g:G,E↪P g⊕Unit)
    (T:Matrix (C×G) E K) :
    ∃ l:MarkedLocalDirections C G E→K,
      (∑j,l j•(coloredGroupJ P*outer (markedUniformV P slot j) (markedUniformW P tail sel slot j)*
        (receiverSelect sel).transpose))=T := by
  classical
  apply selected_outer_onto (coloredGroupJ P) (receiverSelect sel) (markedUniformV P slot)
    (markedUniformW P tail sel slot) (Equiv.refl _) 1 1 _ (by simp) T
  intro i j
  rw [markedUniformJ_selected,markedUniformF_selected P tail sel disj]
  rcases i with ⟨cg,e⟩
  rcases j with ⟨cg',e'⟩
  by_cases h:cg'=cg <;> by_cases he:e'=e
  · subst cg';subst e';simp
  · have ne:(cg,e)≠(cg',e'):=fun h0=>he (congrArg Prod.snd h0).symm
    simp [Matrix.one_apply,h,he,ne]
  · have ne:(cg,e)≠(cg',e'):=fun h0=>h (congrArg Prod.fst h0).symm
    simp [Matrix.one_apply,h,he,ne]
  · have ne:(cg,e)≠(cg',e'):=fun h0=>h (congrArg Prod.fst h0).symm
    simp [Matrix.one_apply,h,he,ne]

/-- Actual full ambient augmented source/receiver interpolation. The
    singleton receiver's genuine coordinate radials are the complement
    of the selected marked rows; source free coordinates are literal
    tail×color, and corrections use just ordinary real B velocities. -/
theorem markedUniform_augmented (tail:VarGroupTail P↪A) (sel:E↪A)
    (disj:∀t e,tail t≠sel e) (slot:∀g:G,E↪P g⊕Unit) :
    letI:Fintype (Unselected sel):=Fintype.ofFinite _
    ∀ T:Matrix (ColoredGroupRow (C:=C) P) A K,
    ∃ U:Matrix (ColoredFreeCell (C:=C) P) A K,
    ∃ V:Matrix (ColoredGroupRow (C:=C) P) (Unselected sel) K,
    ∃ l:MarkedLocalDirections C G E→K,
      coloredGroupA P*U+V*(receiverRadial sel).transpose+
        (∑j,l j•outer (markedUniformV P slot j) (markedUniformW P tail sel slot j))=T := by
  classical
  dsimp only
  letI:Fintype (Unselected sel):=Fintype.ofFinite _
  apply augmented_surjective (coloredGroupA P) (receiverRadial sel).transpose (coloredGroupJ P) (receiverSelect sel)
  · exact coloredGroup_kernel P
  · intro x hx
    simpa only [Matrix.transpose_transpose] using receiver_coordinate_kernel sel x hx
  · exact receiverSelect_onto sel
  · exact markedUniform_projected_onto P tail sel disj slot

#print axioms markedUniformFree_read
#print axioms markedUniform_projected_onto
#print axioms markedUniform_augmented
end RectangularH3.FBOriginalV24
