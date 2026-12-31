import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/- Variable group sizes for marked-source pair5: actual ordinary labels
   per group are its equality classes, one designated base label. Every
   real free tail column is one non-base coordinate difference, not a
   repeated physical resource. Group size may vary (4/5/6). -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K G:Type*} [CommRing K] [Fintype G]
variable (P:G→Type*) [∀ g,Fintype (P g)]

abbrev VarGroupRow := Σ g:G,P g⊕Unit
abbrev VarGroupTail := Σ g:G,P g

def varGroupFree : VarGroupTail P↪VarGroupRow P where
  toFun := fun t=>⟨t.1,.inl t.2⟩
  inj' := by
    intro t u e
    cases t;cases u
    cases e;rfl

def varGroupBase (g:G):VarGroupRow P:=⟨g,.inr ()⟩

omit [Fintype G] [∀ g,Fintype (P g)] in
theorem varGroupFree_ne_base (t:VarGroupTail P) (g:G):varGroupFree P t≠varGroupBase P g := by
  intro h
  cases t
  cases h

omit [Fintype G] [∀ g,Fintype (P g)] in
theorem varGroupBase_injective:Function.Injective (varGroupBase P):=fun _ _ eq=>congrArg Sigma.fst eq

noncomputable def varGroupJ : Matrix G (VarGroupRow P) K:=by
  classical
  exact fun g o=>if g=o.1 then 1 else 0
noncomputable def varGroupA : Matrix (VarGroupRow P) (VarGroupTail P) K:=by
  classical
  exact fun o t=>(if o=varGroupFree P t then 1 else 0)-(if o=varGroupBase P t.1 then 1 else 0)

/-- Exact sum on each true group. -/
theorem varGroupJ_eval (z:VarGroupRow P→K) (g:G) : (varGroupJ (K:=K) P).mulVec z g=
    (∑ t:P g,z ⟨g,.inl t⟩)+z (varGroupBase P g) := by
  classical
  change (∑ o:VarGroupRow P,(if g=o.1 then 1 else 0)*z o)=_
  rw [Fintype.sum_sigma,Finset.sum_eq_single g]
  · rw [Fintype.sum_sum_type]
    simp [varGroupBase]
  · intro j _ h; simp [Ne.symm h]
  · simp

/-- Readback of any actual free ordinary source row in the differences
    matrix: its own column is 1, all others zero. -/
theorem varGroupA_free_eval (v:VarGroupTail P→K) (t:VarGroupTail P) :
    (varGroupA (K:=K) P).mulVec v (varGroupFree P t)=v t := by
  classical
  change (∑ u:VarGroupTail P,((if varGroupFree P t=varGroupFree P u then 1 else 0)-
    (if varGroupFree P t=varGroupBase P u.1 then 1 else 0))*v u)=_
  simp only [varGroupFree_ne_base,if_false,sub_zero]
  rw [Finset.sum_eq_single t]
  · simp
  · intro u _ h
    have ne:varGroupFree P t≠varGroupFree P u:=fun eq=>h ((varGroupFree P).injective eq).symm
    simp [ne]
  · simp

/-- Base row is the literal negative sum of its own nonbase free columns. -/
theorem varGroupA_base_eval (v:VarGroupTail P→K) (g:G) :
    (varGroupA (K:=K) P).mulVec v (varGroupBase P g)=-(∑ t:P g,v ⟨g,t⟩) := by
  classical
  change (∑ u:VarGroupTail P,((if varGroupBase P g=varGroupFree P u then 1 else 0)-
    (if varGroupBase P g=varGroupBase P u.1 then 1 else 0))*v u)=_
  have ne (u:VarGroupTail P):varGroupBase P g≠varGroupFree P u:=Ne.symm (varGroupFree_ne_base P u g)
  simp only [ne,if_false]
  rw [Fintype.sum_sigma,Finset.sum_eq_single g]
  · simp [←Finset.sum_neg_distrib]
  · intro j _ hj
    have nn: varGroupBase P g≠varGroupBase P j:=fun eq=>hj ((varGroupBase_injective P eq).symm)
    simp [nn]
  · simp

/-- The actual free difference-column span is the exact group-sum kernel. -/
theorem varGroup_kernel (z:VarGroupRow P→K) (hz:(varGroupJ P).mulVec z=0) :
    ∃v:VarGroupTail P→K,(varGroupA P).mulVec v=z := by
  classical
  let v:VarGroupTail P→K:=fun t=>z (varGroupFree P t)
  refine ⟨v,?_⟩
  funext u
  rcases u with ⟨g,t|base⟩
  · exact varGroupA_free_eval P v ⟨g,t⟩
  · cases base
    change (varGroupA P).mulVec v (varGroupBase P g)=z (varGroupBase P g)
    rw [varGroupA_base_eval]
    have h:=congrFun hz g
    rw [varGroupJ_eval] at h
    change (∑ t:P g,z ⟨g,.inl t⟩)+z (varGroupBase P g)=0 at h
    have h':z (varGroupBase P g)+(∑ t:P g,v ⟨g,t⟩)=0:=by
      change z (varGroupBase P g)+(∑ t:P g,z ⟨g,.inl t⟩)=0
      rw [add_comm]
      exact h
    exact neg_eq_of_add_eq_zero_left h' 

omit [Fintype G] [∀ g,Fintype (P g)] in
/-- Any designated nonbase actual label reads one genuine free tail
    coordinate exactly. Two independent colors can bijectively choose
    their respective designated columns as tail1 and tail2. -/
theorem varGroupA_designated_row (t u:VarGroupTail P) :
    (varGroupA (K:=K) P) (varGroupFree P t) u=@ite K (t=u) (Classical.propDecidable _) 1 0 := by
  classical
  unfold varGroupA
  simp [varGroupFree_ne_base]

#print axioms varGroupFree_ne_base
#print axioms varGroupBase_injective
#print axioms varGroupJ_eval
#print axioms varGroupA_free_eval
#print axioms varGroupA_base_eval
#print axioms varGroup_kernel
#print axioms varGroupA_designated_row
end RectangularH3.FBOriginalV24
