import FBPair5LiteralColorSolveV2_2039
import FBDirectSumKernelsV3_2039

/- Actual physical source tuple for original pair5. Three genuine source
   B colors, separate true free tail-coordinate bases, and exactly two
   designated ordinary labels moved into the marked B column. The two
   extra private-arm products are proved literal isolated label vectors. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
noncomputable section
variable {K:Type*} [CommRing K]

abbrev Pair5Rows := VarGroupRow Pair5Nonbase⊕(VarGroupRow Pair5Nonbase⊕VarGroupRow Pair5ThirdNonbase)
abbrev Pair5Targets := Fin 5⊕(Fin 5⊕Fin 4)
abbrev Pair5Tails := VarGroupTail Pair5Nonbase⊕(VarGroupTail Pair5Nonbase⊕VarGroupTail Pair5ThirdNonbase)

def pair5RowGroup : Pair5Rows→Pair5Targets
  | .inl l=>.inl l.1
  | .inr (.inl l)=>.inr (.inl l.1)
  | .inr (.inr l)=>.inr (.inr l.1)

def pair5RowColor : Pair5Rows→Fin 3
  | .inl _=>0
  | .inr (.inl _)=>1
  | .inr (.inr _)=>2

def pair5TargetColor : Pair5Targets→Fin 3
  | .inl _=>0
  | .inr (.inl _)=>1
  | .inr (.inr _)=>2

def pair5Label1:Pair5Rows:=.inl (varGroupFree Pair5Nonbase pair5DesignatedTail)
def pair5Label2:Pair5Rows:=.inr (.inl (varGroupFree Pair5Nonbase pair5DesignatedTail))

noncomputable def pair5EqBase:VarGroupTail Pair5Nonbase≃Fin 19:=
  Fintype.equivOfCardEq (pair5_tail_count.trans (Fintype.card_fin _).symm)
noncomputable def pair5Tail1:VarGroupTail Pair5Nonbase≃Fin 19:=
  pair5EqBase.trans (Equiv.swap (pair5EqBase pair5DesignatedTail) 0)
noncomputable def pair5Tail2:VarGroupTail Pair5Nonbase≃Fin 19:=
  pair5EqBase.trans (Equiv.swap (pair5EqBase pair5DesignatedTail) 1)
noncomputable def pair5Tail3:VarGroupTail Pair5ThirdNonbase≃Fin 19:=
  Fintype.equivOfCardEq (pair5_third_tail_count.trans (Fintype.card_fin _).symm)

theorem pair5_tail1_design:pair5Tail1 pair5DesignatedTail=0:=by simp [pair5Tail1]
theorem pair5_tail2_design:pair5Tail2 pair5DesignatedTail=1:=by simp [pair5Tail2]

/-- Actual free physical product cells: tail A coordinate and nonmarked
    source B color. The three true color bases use the same 19 A rows. -/
noncomputable def pair5TailCell:Pair5Tails↪Fin 19×Fin 3 where
  toFun t:=match t with
    | .inl t=>(pair5Tail1 t,0)
    | .inr (.inl t)=>(pair5Tail2 t,1)
    | .inr (.inr t)=>(pair5Tail3 t,2)
  inj' :=by
    rintro (x|(x|x)) (y|(y|y)) eq
    · exact congrArg Sum.inl (pair5Tail1.injective (congrArg Prod.fst eq))
    · have h:=congrArg Prod.snd eq;cases h
    · have h:=congrArg Prod.snd eq;cases h
    · have h:=congrArg Prod.snd eq;cases h
    · exact congrArg (fun t=>Sum.inr (Sum.inl t)) (pair5Tail2.injective (congrArg Prod.fst eq))
    · have h:=congrArg Prod.snd eq;cases h
    · have h:=congrArg Prod.snd eq;cases h
    · have h:=congrArg Prod.snd eq;cases h
    · exact congrArg (fun t=>Sum.inr (Sum.inr t)) (pair5Tail3.injective (congrArg Prod.fst eq))

/-- True first-axis factor: independent group-difference columns in its
    color, and actual class indicators on the six physical marked rows. -/
noncomputable def pair5XTail (l:Pair5Rows) (t:Fin 19):K:=match l with
  | .inl l=>varGroupA Pair5Nonbase l (pair5Tail1.symm t)
  | .inr (.inl l)=>varGroupA Pair5Nonbase l (pair5Tail2.symm t)
  | .inr (.inr l)=>varGroupA Pair5ThirdNonbase l (pair5Tail3.symm t)
noncomputable def pair5XMark (l:Pair5Rows) (i:Fin 6):K:=match l with
  | .inl l=>if pair5Rep l.1 i=pair5ReadClass l then 1 else 0
  | .inr (.inl l)=>if pair5Rep l.1 i=pair5ReadClass l then 1 else 0
  | .inr (.inr l)=>if pair5ThirdRep l.1 i=pair5ReadThirdClass l then 1 else 0
noncomputable def pair5X (l:Pair5Rows) (a:Fin 25):K:=
  if h:a.val<6 then pair5XMark l ⟨a.val,h⟩ else pair5XTail l ⟨a.val-6,by omega⟩

/-- True width-four B factor. Only the two designated ordinary labels
    get additional coefficient at the marked column 0; neither their
    nonmarked color products nor any true free cell changes. -/
noncomputable def pair5Y (l:Pair5Rows) (b:Fin 4):K:=by
  classical
  exact if b=0 then if l=pair5Label1∨l=pair5Label2 then 1 else 0
  else if b.val=(pair5RowColor l).val+1 then 1 else 0

noncomputable def pair5A0:Matrix Pair5Rows Pair5Tails K:=
  physicalDirectSum (varGroupA Pair5Nonbase)
    (physicalDirectSum (varGroupA Pair5Nonbase) (varGroupA Pair5ThirdNonbase))
noncomputable def pair5J:Matrix Pair5Targets Pair5Rows K:=
  physicalDirectSum (varGroupJ Pair5Nonbase)
    (physicalDirectSum (varGroupJ Pair5Nonbase) (varGroupJ Pair5ThirdNonbase))

/-- Actual free matrix is exactly the direct sum of three real group
    difference matrices. The additional marked B0 tilt does not enter it. -/
theorem pair5_free_physical_read (l:Pair5Rows) (t:Pair5Tails) :
    pair5A0 l t=pair5X (K:=K) l ⟨(pair5TailCell t).1.val+6,by omega⟩*
      pair5Y l ⟨(pair5TailCell t).2.val+1,by omega⟩ := by
  classical
  rcases t with t|(t|t)
  · change pair5A0 l (.inl t)=pair5X (K:=K) l ⟨(pair5Tail1 t).val+6,by omega⟩*pair5Y l 1
    rcases l with l|(l|l) <;> simp [pair5A0,physicalDirectSum,pair5X,pair5XTail,pair5Y,pair5RowColor]
  · change pair5A0 l (.inr (.inl t))=pair5X (K:=K) l ⟨(pair5Tail2 t).val+6,by omega⟩*pair5Y l 2
    rcases l with l|(l|l) <;> simp [pair5A0,physicalDirectSum,pair5X,pair5XTail,pair5Y,pair5RowColor]
  · change pair5A0 l (.inr (.inr t))=pair5X (K:=K) l ⟨(pair5Tail3 t).val+6,by omega⟩*pair5Y l 3
    rcases l with l|(l|l) <;> simp [pair5A0,physicalDirectSum,pair5X,pair5XTail,pair5Y,pair5RowColor]

theorem pair5_kernel_exact (z:Pair5Rows→K) (hz:(pair5J (K:=K)).mulVec z=0) :
    ∃v:Pair5Tails→K,(pair5A0 (K:=K)).mulVec v=z := by
  apply physicalDirectSum_kernel (varGroupA Pair5Nonbase)
      (physicalDirectSum (varGroupA Pair5Nonbase) (varGroupA Pair5ThirdNonbase))
      (varGroupJ Pair5Nonbase) (physicalDirectSum (varGroupJ Pair5Nonbase) (varGroupJ Pair5ThirdNonbase))
  · exact varGroup_kernel Pair5Nonbase
  · exact physicalDirectSum_kernel _ _ _ _ (varGroup_kernel Pair5Nonbase) (varGroup_kernel Pair5ThirdNonbase)
  · exact hz

/-- Actual source row/group scalar: one exactly on its own real group. -/
theorem pair5J_read (g:Pair5Targets) (l:Pair5Rows):
    pair5J (K:=K) g l=if g=pair5RowGroup l then 1 else 0 := by
  classical
  rcases g with g|(g|g) <;> rcases l with l|(l|l) <;>
    simp [pair5J,physicalDirectSum,varGroupJ,pair5RowGroup]

/-- The literal first extra tail×marked-col0 source product isolates only
    the designated ordinary label in color1 (not the other tilt). -/
theorem pair5_extra0_actual (l:Pair5Rows):
    pair5X (K:=K) l 6*pair5Y l 0=@ite K (l=pair5Label1) (Classical.propDecidable _) 1 0 := by
  classical
  have t1:pair5Tail1.symm 0=pair5DesignatedTail:=by
    rw [←pair5_tail1_design,Equiv.symm_apply_apply]
  have t2:pair5Tail2.symm 0≠pair5DesignatedTail:=by
    intro h
    have e:=congrArg pair5Tail2 h
    rw [Equiv.apply_symm_apply,pair5_tail2_design] at e
    exact (by decide: (0:Fin 19)≠1) e
  by_cases h1:l=pair5Label1
  · subst l
    have hX:pair5X (K:=K) pair5Label1 6=1:=by
      simp [pair5X,pair5Label1,pair5XTail,t1,varGroupA_designated_row]
    have hY:pair5Y (K:=K) pair5Label1 0=1:=by
      simp [pair5Y]
    rw [hX,hY,mul_one,if_pos rfl]
  · by_cases h2:l=pair5Label2
    · subst l
      have hX:pair5X (K:=K) pair5Label2 6=0:=by
        simp [pair5X,pair5Label2,pair5XTail,varGroupA_designated_row,Ne.symm t2]
      rw [hX,zero_mul,if_neg h1]
    · have hY:pair5Y (K:=K) l 0=0:=by
        unfold pair5Y
        rw [if_pos rfl,if_neg (fun z=>z.elim h1 h2)]
      rw [hY,mul_zero,if_neg h1]

/-- The second extra is genuinely the independent color2 label, since its
    actual tail basis reads coordinate1 rather than coordinate0. -/
theorem pair5_extra1_actual (l:Pair5Rows):
    pair5X (K:=K) l 7*pair5Y l 0=@ite K (l=pair5Label2) (Classical.propDecidable _) 1 0 := by
  classical
  have t2:pair5Tail2.symm 1=pair5DesignatedTail:=by
    rw [←pair5_tail2_design,Equiv.symm_apply_apply]
  have t1:pair5Tail1.symm 1≠pair5DesignatedTail:=by
    intro h
    have e:=congrArg pair5Tail1 h
    rw [Equiv.apply_symm_apply,pair5_tail1_design] at e
    exact (by decide: (1:Fin 19)≠0) e
  by_cases h2:l=pair5Label2
  · subst l
    have hX:pair5X (K:=K) pair5Label2 7=1:=by
      simp [pair5X,pair5Label2,pair5XTail,t2,varGroupA_designated_row]
    have hY:pair5Y (K:=K) pair5Label2 0=1:=by
      simp [pair5Y]
    rw [hX,hY,mul_one,if_pos rfl]
  · by_cases h1:l=pair5Label1
    · subst l
      have hX:pair5X (K:=K) pair5Label1 7=0:=by
        simp [pair5X,pair5Label1,pair5XTail,varGroupA_designated_row,Ne.symm t1]
      rw [hX,zero_mul,if_neg h2]
    · have hY:pair5Y (K:=K) l 0=0:=by
        unfold pair5Y
        rw [if_pos rfl,if_neg (fun z=>z.elim h1 h2)]
      rw [hY,mul_zero,if_neg h2]

#print axioms pair5_tail1_design
#print axioms pair5_tail2_design
#print axioms pair5_free_physical_read
#print axioms pair5_kernel_exact
#print axioms pair5J_read
#print axioms pair5_extra0_actual
#print axioms pair5_extra1_actual
end
end RectangularH3.FBOriginalV24
