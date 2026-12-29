import Quotient788
namespace RectangularH3.Upper.Move
open Finset
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 125000
variable {n m:ℕ} {s:Finset (Fin n)} {V O:Mat n m} {x y:Fin m} {i j:Fin n}

def shift789 (V:Mat n m) (i:Fin n) (x y:Fin m):Mat n m :=
  Function.update V i (insert y ((V i).erase x))

theorem shiftSize (h:x∈V i) (no:y∉V i) (k:Fin n) :
    (shift789 V i x y k).card=(V k).card := by
  by_cases w:k=i
  · subst k
    unfold shift789
    rw [Function.update_self,card_insert_of_notMem (by simp [no]),card_erase_add_one h]
  simp [shift789,w]

theorem shiftLoad (hi:i∈s) (h:x∈V i) (no:y∉V i) (t:Fin m) :
    load s (shift789 V i x y) t + (if t=x then 1 else 0) =
      load s V t + (if t=y then 1 else 0) := by
  have xy:x≠y:=by rintro rfl;contradiction
  have z:=changeLoad hi V (insert y ((V i).erase x)) t
  unfold shift789
  by_cases a:t=x
  · subst t;simp [xy,h] at z ⊢;exact z
  by_cases b:t=y
  · subst t;simp [xy.symm,no] at z ⊢;exact z
  have g:t∈insert y ((V i).erase x) ↔ t∈V i:=by simp [a,b]
  rw [if_congr g rfl rfl] at z
  simp [a,b];omega

theorem replace789 (hi:i∈s) (dis:∀k∈s,Disjoint (O k) (V k))
    (_hx:x∈O i) (_ny:y∉O i) (nx:y∉V i)
    (k:Fin n) (hk:k∈s) : Disjoint (shift789 O i x y k) (V k) := by
  by_cases h:k=i
  · subst k
    rw [shift789,Function.update_self]
    exact disjoint_left.mpr fun t ht vt=>(mem_insert.mp ht).elim
      (fun e=>nx (e ▸ vt)) (fun o=>disjoint_left.mp (dis i hi) (mem_of_mem_erase o) vt)
  rw [shift789,Function.update_of_ne h];exact dis k hk

theorem double789 (hi:i∈s) (hj:j∈s) (dis:∀k∈s,Disjoint (O k) (V k))
    (hx:x∈O i) (_ny:y∉O i) (vy:y∈V i)
    (vx:x∈V j) (nv:y∉V j) (no:y∉O j) :
    ∃ W:Mat n m, (∀k,(W k).card=(V k).card) ∧
      (∀k∈s,Disjoint (shift789 O i x y k) (W k)) ∧ (∀t,load s W t=load s V t) := by
  have nx:x∉V i:=disjoint_left.mp (dis i hi) hx
  have ij:i≠j:=by rintro rfl;contradiction
  let B:=shift789 V i y x
  have bj:B j=V j:=by simp [B,shift789,ij.symm]
  have h:x∈B j:=by rwa [bj]
  have f:y∉B j:=by rwa [bj]
  refine ⟨shift789 B j x y,fun k=>(shiftSize h f k).trans (shiftSize vy nx k),?_,?_⟩
  · intro k hk
    by_cases u:k=i
    · subst k
      rw [show shift789 B j x y i=B i by simp [shift789,ij]]
      simp only [B,shift789,Function.update_self]
      have xy:x≠y:=by rintro rfl;contradiction
      apply disjoint_left.mpr
      intro t ht vt
      simp only [mem_insert,mem_erase] at ht vt
      rcases ht with rfl|⟨ne,oh⟩
      · exact vt.elim (fun e=>xy e.symm) (fun z=>z.1 rfl)
      exact vt.elim ne (fun z=>disjoint_left.mp (dis i hi) oh z.2)
    rw [shift789,Function.update_of_ne u]
    by_cases w:k=j
    · subst k
      rw [shift789,Function.update_self,bj]
      exact disjoint_left.mpr fun t ot vt=>(mem_insert.mp vt).elim
        (fun e=>no (e ▸ ot)) (fun v=>disjoint_left.mp (dis j hj) ot (mem_of_mem_erase v))
    simp only [B,shift789,Function.update_of_ne w,Function.update_of_ne u]
    exact dis k hk
  intro t
  have one:=shiftLoad hi vy nx t
  change load s B t+_= _ at one
  have two:=shiftLoad hj h f t
  omega
#print axioms double789
end RectangularH3.Upper.Move
