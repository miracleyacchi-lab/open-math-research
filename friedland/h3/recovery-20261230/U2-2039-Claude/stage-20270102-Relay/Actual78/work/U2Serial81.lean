import U2Final80
namespace RectangularH3.U2Jan.High77
open Module Submodule Triangle
open CentralRounding CentralCycle CentralPlan CentralColumns Boundary
open Repeat Repeat.Fill Repeat.Fill.Shared Repeat.Physical
noncomputable section
set_option Elab.async false
set_option maxRecDepth 62000
set_option maxHeartbeats 4500000
variable {a b c t n z : ℕ} {T:Table} {i:Fin a}

open RectangularH3.DuetU2
namespace Flex81
open Pieces80
open Receiver79
open Glue78 Glue78.Relax
open Global78 Open78
variable {m k l:ℕ} {I:Type} 

open Assembly


theorem serial (i:Fin a) (y:Fin n) : ∃ (x:Fin a) (j:Fin (M a n (i.val+x.val))),
    y.val=addr a n i.val x.val j.val := by
  have ha:0<a:=Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let J:=Σ x:Fin a,Fin (M a n (i.val+x.val))
  let f:J → Fin n:=fun q=>⟨addr a n i.val q.1.val q.2.val,addr_bound ha q.2.isLt⟩
  have inj:Function.Injective f:=by
    rintro ⟨x,k⟩ ⟨x',k'⟩ eq
    obtain ⟨e,t⟩:=addr_inj i.isLt x.isLt x'.isLt k.isLt k'.isLt (congrArg Fin.val eq)
    have h:x=x':=Fin.ext e
    subst x'
    rw [show k=k' from Fin.ext t]
  have total:Fintype.card J=Fintype.card (Fin n):=by
    unfold J
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun x=>M a n (i.val+x)) _]
    have eq:=Repeat.Fill.run a n i.val a
    rw [Nat.add_mul,Nat.add_mul_div_left _ _ ha] at eq
    omega
  obtain ⟨⟨x,j⟩,e⟩:=((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,total⟩).2 y
  exact ⟨x,j,congrArg Fin.val e.symm⟩

theorem free_position (i:Fin a) (w:Fit T a b c n z i.val) (o:Order T a z i.val n)
    (ho:∀ j,(o (.inl j)).val=addr a n i.val (position T a z i.val j).1 (position T a z i.val j).2)
    (v:Fin (flexible T a z i.val)) :
    ∃ (x:Fin a) (j:Fin (M a n (i.val+x.val))), (o (.inr v)).val=addr a n i.val x.val j.val ∧
      x.val≠2 ∧ p T z ((i.val+x.val)%a)≤j.val := by
  obtain ⟨x,j,hj⟩:=serial i (o (.inr v))
  have no (r:Reserved T a z i.val) (eq:position T a z i.val r=(x.val,j.val)) : False := by
    have e:=ho r
    rw [eq,←hj] at e
    cases o.injective (Fin.ext e)
  have ha:=w.ha
  have m:j.val<T.M (i.val+x.val):=by rw [w.mass];exact j.isLt
  by_cases e2:x.val=2
  · rw [congrArg (fun t=>T.M (i.val+t)) e2] at m
    exact (no (.inl (.inl ⟨j.val,m⟩)) (by simp [position,e2])).elim
  refine ⟨x,j,hj,e2,?_⟩
  by_contra! e
  by_cases e1:x.val=1
  · rw [congrArg (fun t=>T.M (i.val+t)) e1] at m
    exact no (.inl (.inr ⟨j.val,m⟩)) (by simp [position,e1])
  by_cases e0:x.val=0
  · rw [show (i.val+x.val)%a=i.val by rw [e0,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]] at e
    have q:j.val<(site T z i.val).P:=e.trans_le (Nat.le_add_right _ _)
    exact no (.inr (.inl ⟨j.val,q⟩)) (by simp [position,e0])
  let k:Fin (a-3):=⟨x.val-3,by omega⟩
  have ke:3+k.val=x.val:=by unfold k;dsimp;omega
  have low:j.val<p T z (source a i.val k.val):=by
    unfold source
    rw [Nat.add_assoc,ke]
    exact e
  exact no (.inr (.inr (.inr (.inr ⟨k,⟨j.val,low⟩⟩)))) (by simp [position,ke])

#print axioms serial
#print axioms free_position

end Flex81
end
end RectangularH3.U2Jan.High77

