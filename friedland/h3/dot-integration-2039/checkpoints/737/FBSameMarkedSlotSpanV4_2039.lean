import FBSameMarkedPolynomialsV2_2039
import Mathlib.Tactic.Ring

/- Structural slot span through actual columns. This proves each
   auxiliary span by ordinary linear combinations, not a matrix test.
   The group base slot is the sum of its true ordinary rows. -/
namespace RectangularH3.FBOriginalV24
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
variable {a n d:Nat}

def smAxis {I:Type*} [DecidableEq I] (i:I):I→ℂ:=fun j=>if j=i then 1 else 0
def smTensor {A B:Type*} (x:A→ℂ) (y:B→ℂ):A×B→ℂ:=fun ab=>x ab.1*y ab.2
def smCell (i:Fin a) (b:Fin 4):Fin a×Fin 4→ℂ:=smTensor (smAxis i) (smAxis b)

noncomputable def smAuxTarget (L:SameMarkedLayout a n d) (g:Fin d):
    Matrix (Fin a×Fin 4) (SMRad n⊕SMCorr a n d) ℂ:=
  (smTargetPoly L g).map (MvPolynomial.eval (smAuxEval L g))

noncomputable def smAuxRange (L:SameMarkedLayout a n d) (g:Fin d):
    Submodule ℂ (Fin a×Fin 4→ℂ):=LinearMap.range (smAuxTarget L g).mulVecLin

/-- A literal admitted matrix column, not an arbitrary selected normal. -/
theorem smMatrixColumn_mem {I J:Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (M:Matrix I J ℂ) (j:J):(fun i=>M i j)∈LinearMap.range M.mulVecLin:=by
  classical
  refine ⟨Pi.single j (1:ℂ),?_⟩
  funext i
  change (∑ k:J,M i k*(Pi.single j (1:ℂ) : J → ℂ) k)=M i j
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ ne
    simp [Pi.single_apply,ne]
  · simp

/-- Each actual ordinary radial product is admitted at this same group
    target matrix, with the SAME actual factor values. -/
theorem smAuxRadial_mem (L:SameMarkedLayout a n d) (target:Fin d) (l:Fin n):
    smTensor (smXval L (smAuxEval L target) l)
      (smYgval L (smAuxEval L target) (L.group l))∈smAuxRange L target:=by
  classical
  have h:=smMatrixColumn_mem (smAuxTarget L target) (.inl (.inl l))
  have eq:(fun ab=>smAuxTarget L target ab (.inl (.inl l)))=
      smTensor (smXval L (smAuxEval L target) l)
        (smYgval L (smAuxEval L target) (L.group l)):=by
    funext ab
    change eval (smAuxEval L target) (smX L l ab.1*smY L l ab.2)=_
    rw [map_mul]
    rfl
  rw [eq] at h
  exact h

/-- Actual ordinary B direction at a label in the target group. -/
theorem smAuxOrdB_mem (L:SameMarkedLayout a n d) (target:Fin d) (l:Fin n) (b:Fin 4)
    (hl:L.group l=target):
    smTensor (smXval L (smAuxEval L target) l) (smAxis b)∈smAuxRange L target:=by
  classical
  have h:=smMatrixColumn_mem (smAuxTarget L target) (.inr (.inl (l,b)))
  have eq:(fun ab=>smAuxTarget L target ab (.inr (.inl (l,b))))=
      smTensor (smXval L (smAuxEval L target) l) (smAxis b):=by
    funext ab
    change eval (smAuxEval L target) (if L.group l=target then
      smX L l ab.1*MvPolynomial.C (if ab.2=b then 1 else 0) else 0)=_
    rw [if_pos hl,map_mul,MvPolynomial.eval_C]
    rfl
  rw [eq] at h
  exact h

/-- Actual ordinary A direction on the real target group base label. -/
theorem smAuxOrdA_mem (L:SameMarkedLayout a n d) (target:Fin d) (i:Fin a):
    smTensor (smAxis i) (smYgval L (smAuxEval L target) target)∈smAuxRange L target:=by
  classical
  have h:=smMatrixColumn_mem (smAuxTarget L target) (.inr (.inr (target,i)))
  have eq:(fun ab=>smAuxTarget L target ab (.inr (.inr (target,i))))=
      smTensor (smAxis i) (smYgval L (smAuxEval L target) target):=by
    funext ab
    change eval (smAuxEval L target) (if target=target then
      MvPolynomial.C (if ab.1=i then 1 else 0)*smYg L target ab.2 else 0)=_
    rw [if_pos rfl,map_mul,MvPolynomial.eval_C]
    rfl
  rw [eq] at h
  exact h

/-- Real slot lift: for any common B vector v, the assigned slot-axis
    tensor is a combination of true X rows of its own group. The
    submodule may be the radial or ordinary-B actual target span. -/
theorem smAuxSlot_mem (L:SameMarkedLayout a n d) (target:Fin d)
    (S:Submodule ℂ (Fin a×Fin 4→ℂ)) (l:Fin n) (i:Fin a) (v:Fin 4→ℂ)
    (assigned:L.slot target l=some i)
    (actual:∀ l',L.group l'=L.group l→
      smTensor (smXval L (smAuxEval L target) l') v∈S):
    smTensor (smAxis i) v∈S:=by
  classical
  by_cases leader:l=L.base (L.group l)
  · let g:=L.group l
    have hl:l=L.base g:=leader
    have hg:L.group (L.base g)=L.group l:=by rw [L.base_group]
    have sx (j:Fin a):smAxis i j=
        smXval L (smAuxEval L target) (L.base g) j+
        ∑u:SMFree a,if L.group (L.freeLabel u)=g then
          smXval L (smAuxEval L target) (L.freeLabel u) j else 0:=by
      rw [smAuxX_group_sum]
      rw [←hl,assigned]
      by_cases e:j=i
      · subst j
        simp [smAxis]
      · simp [smAxis,e,Ne.symm e]
    let row:=smTensor (smXval L (smAuxEval L target) (L.base g)) v
    let rest:SMFree a→(Fin a×Fin 4→ℂ):=fun u=>
      if L.group (L.freeLabel u)=g then
        smTensor (smXval L (smAuxEval L target) (L.freeLabel u)) v else 0
    have hrow:row∈S:=actual (L.base g) hg
    have hrest:∀u,rest u∈S:=by
      intro u
      by_cases e:L.group (L.freeLabel u)=g
      · change (if L.group (L.freeLabel u)=g then
            smTensor (smXval L (smAuxEval L target) (L.freeLabel u)) v else 0)∈S
        rw [if_pos e]
        exact actual (L.freeLabel u) e
      · change (if L.group (L.freeLabel u)=g then
            smTensor (smXval L (smAuxEval L target) (L.freeLabel u)) v else 0)∈S
        rw [if_neg e]
        exact S.zero_mem
    have hsum:row+∑u,rest u∈S:=S.add_mem hrow (S.sum_mem fun u _=>hrest u)
    have eq:smTensor (smAxis i) v=row+∑u,rest u:=by
      funext ab
      change smAxis i ab.1*v ab.2=row ab+(∑u,rest u) ab
      rw [sx,add_mul,Finset.sum_mul]
      change smXval L (smAuxEval L target) (L.base g) ab.1*v ab.2+
          ∑u,(if L.group (L.freeLabel u)=g then
            smXval L (smAuxEval L target) (L.freeLabel u) ab.1 else 0)*v ab.2=
        smXval L (smAuxEval L target) (L.base g) ab.1*v ab.2+(∑u,rest u) ab
      rw [Finset.sum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      by_cases e:L.group (L.freeLabel u)=g
      · simp [rest,e,smTensor]
      · simp [rest,e]
    rw [eq]
    exact hsum
  · let u:=L.freeOf l
    have hl:L.freeLabel u=l:=L.free_right l leader
    have eq:smXval L (smAuxEval L target) l=smAxis i:=by
      funext j
      rw [←hl,smAuxX_free,hl,assigned]
      by_cases e:j=i
      · subst j
        simp [smAxis]
      · simp [smAxis,e,Ne.symm e]
    rw [←eq]
    exact actual l rfl

/-- An assigned actual slot supplies its actual group y radial product. -/
theorem smAuxRadialSlot_mem (L:SameMarkedLayout a n d) (target:Fin d)
    (l:Fin n) (i:Fin a) (assigned:L.slot target l=some i):
    smTensor (smAxis i) (smYgval L (smAuxEval L target) (L.group l))∈smAuxRange L target:=by
  apply smAuxSlot_mem L target _ l i _ assigned
  intro l' e
  rw [←e]
  exact smAuxRadial_mem L target l'

/-- An assigned actual slot in the target group supplies its true
    ordinary B coordinate direction. -/
theorem smAuxBSlot_mem (L:SameMarkedLayout a n d) (target:Fin d)
    (l:Fin n) (i:Fin a) (b:Fin 4) (assigned:L.slot target l=some i)
    (group:L.group l=target):
    smCell i b∈smAuxRange L target:=by
  apply smAuxSlot_mem L target _ l i _ assigned
  intro l' e
  exact smAuxOrdB_mem L target l' b (e.trans group)

/-- The actual radial slot tensor is exactly the pure ordinary cell plus
    alpha times the marked-column cell. This is the donor difference. -/
theorem smAuxRadialSlot_combo (L:SameMarkedLayout a n d) (target:Fin d)
    (l:Fin n) (i:Fin a) (assigned:L.slot target l=some i):
    smCell i (L.color (L.group l))+(if L.alpha target (L.group l) then (1:ℂ) else 0)•smCell i 0
      ∈smAuxRange L target:=by
  have h:=smAuxRadialSlot_mem L target l i assigned
  have eq:smTensor (smAxis i) (smYgval L (smAuxEval L target) (L.group l))=
      smCell i (L.color (L.group l))+(if L.alpha target (L.group l) then (1:ℂ) else 0)•smCell i 0:=by
    funext ab
    change smAxis i ab.1*smYgval L (smAuxEval L target) (L.group l) ab.2=
      smAxis i ab.1*smAxis (L.color (L.group l)) ab.2+
        (if L.alpha target (L.group l) then (1:ℂ) else 0)*(smAxis i ab.1*smAxis (0:Fin 4) ab.2)
    rw [smAuxY_read]
    unfold smAxis
    ring
  rwa [eq] at h

#print axioms smMatrixColumn_mem
#print axioms smAuxRadial_mem
#print axioms smAuxOrdB_mem
#print axioms smAuxOrdA_mem
#print axioms smAuxSlot_mem
#print axioms smAuxRadialSlot_mem
#print axioms smAuxBSlot_mem
#print axioms smAuxRadialSlot_combo
end
end RectangularH3.FBOriginalV24
