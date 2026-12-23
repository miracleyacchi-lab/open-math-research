import WidthSecureJoin1338
import Mathlib.Logic.Equiv.Fin.Rotate
namespace RectangularH3.WidthStep
open scoped BigOperators
abbrev WidthVertices1338 (l u : ℕ) := Fin l ⊕ (Fin l ⊕ Fin u)
abbrev WidthGroups1338 (l u : ℕ) := Fin l⊕Fin u

def pairGroup1338 {l u : ℕ} : WidthVertices1338 l u→WidthGroups1338 l u
  | .inl j=>.inl j
  | .inr (.inl j)=>.inl j
  | .inr (.inr j)=>.inr j

def widthDegree1338 {l u : ℕ} (k : ℕ) : WidthVertices1338 l u→ℕ
  | .inl _=>k+1
  | .inr (.inl _)=>k
  | .inr (.inr _)=>k+1

/-- Full low cycle (§5.5). Reserved edges have their original labels
Fin l, and join each matched high to the next low. Every other edge
obeys the matched-pair group prohibition. Exact high/low degree. -/
theorem width_cycle_schedule1338 {l u k m : ℕ} (hl:2≤l) (hk:2≤k)
    (hSum : l*(2*k-1)+u*(k+1)=2*m)
    (hCap1 : 2*k-1≤m) (hCap2 : k+1≤m) :
    ∃ f g : Fin l⊕Fin m→WidthVertices1338 l u,
      (∀ j : Fin l, f (.inl j)=.inl j ∧ g (.inl j)=.inr (.inl (finRotate l j))) ∧
      (∀ e,pairGroup1338 (f e)≠pairGroup1338 (g e)) ∧
      (∀ i,Fintype.card {e // i=f e∨i=g e}=widthDegree1338 k i) := by
  classical
  let s : Fin l→WidthVertices1338 l u := Sum.inl
  let t : Fin l→WidthVertices1338 l u := fun j=>.inr (.inl (finRotate l j))
  let rem : WidthVertices1338 l u→ℕ := Sum.elim (fun _=>k)
    (Sum.elim (fun _=>k-1) (fun _=>k+1))
  have hST (e : Fin l) : pairGroup1338 (s e)≠pairGroup1338 (t e) := by
    intro h
    have he : e=finRotate l e := Sum.inl.inj h
    have h' := congrArg Fin.val he
    rw [finRotate_apply] at h'
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<l)] at h'
    by_cases hLast : e.val+1<l
    · rw [Nat.mod_eq_of_lt hLast] at h';omega
    · have heL : e.val+1=l := by have:=e.isLt;omega
      rw [heL,Nat.mod_self] at h';omega
  have hSum' : ∑ i,rem i=2*m := by
    simp [Fintype.sum_sum_type,rem]
    rw [←hSum]
    have h : l*(k-1)+l*k=l*(2*k-1) := by
      rw [←Nat.mul_add,show k-1+k=2*k-1 by omega]
    omega
  have hCap (g : WidthGroups1338 l u) :
      (∑ i : {i : WidthVertices1338 l u // pairGroup1338 i=g},rem i.val)≤m := by
    cases g with
    | inl j =>
      let P : {i : WidthVertices1338 l u // pairGroup1338 i=.inl j} ≃ Bool:= {
        toFun x:=match x.val with | .inl _=>false | _=>true,
        invFun b:=if b then ⟨.inr (.inl j),rfl⟩ else ⟨.inl j,rfl⟩,
        left_inv x:=by
          rcases x with ⟨x,h⟩
          rcases x with x|x|x
          · have hh : x=j := Sum.inl.inj h
            subst x; rfl
          · have hh : x=j := Sum.inl.inj h
            subst x; rfl
          · simp [pairGroup1338] at h,
        right_inv x:=by cases x <;> rfl }
      have h := Fintype.sum_equiv P (fun i=>rem i.val)
        (fun b=>if b then k-1 else k) (by
          intro i
          rcases i with ⟨i,h⟩
          rcases i with i|i|i
          · rfl
          · rfl
          · simp [pairGroup1338] at h)
      rw [h]
      rw [Fintype.sum_bool]
      simp; omega
    | inr j =>
      let P : {i : WidthVertices1338 l u // pairGroup1338 i=.inr j} ≃ Unit:= {
        toFun _:=(),
        invFun _:=⟨.inr (.inr j),rfl⟩,
        left_inv x:=by
          rcases x with ⟨x,h⟩
          rcases x with x|x|x
          · simp [pairGroup1338] at h
          · simp [pairGroup1338] at h
          · have hh : x=j := Sum.inr.inj h
            subst x;rfl,
        right_inv x:=by cases x; rfl }
      have h := Fintype.sum_equiv P (fun i=>rem i.val) (fun _=>k+1) (by
        intro i
        rcases i with ⟨i,h⟩
        rcases i with i|i|i
        · simp [pairGroup1338] at h
        · simp [pairGroup1338] at h
        · rfl)
      rw [h]
      simpa using hCap2
  have hDegree (i : WidthVertices1338 l u) :
      Fintype.card {e : Fin l // i=s e∨i=t e}+rem i=widthDegree1338 k i := by
    rcases i with j|j|j
    · have h : Fintype.card {e : Fin l // (.inl j : WidthVertices1338 l u)=s e∨
          (.inl j : WidthVertices1338 l u)=t e}=1 := by
        simp [s,t]
      simp only [h,rem,Sum.elim_inl,widthDegree1338]
      omega
    · have h : Fintype.card {e : Fin l // (.inr (.inl j) : WidthVertices1338 l u)=s e∨
          (.inr (.inl j) : WidthVertices1338 l u)=t e}=1 := by
        have hh (e : Fin l) : (j=finRotate l e) ↔ ((finRotate l).symm j=e) := by
          rw [Equiv.symm_apply_eq]
        simp only [s,t,Sum.inr_ne_inl,false_or,Sum.inr.injEq,Sum.inl.injEq,hh]
        exact Fintype.card_subtype_eq' ((finRotate l).symm j)
      simp only [h,rem,Sum.elim_inr,Sum.elim_inl,widthDegree1338]
      omega
    · simp [s,t,rem,widthDegree1338]
  exact secure_join_edges1338 pairGroup1338 (widthDegree1338 k) s t hST rem hSum' hCap hDegree

#print axioms width_cycle_schedule1338
end RectangularH3.WidthStep
