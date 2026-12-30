import FBSingletonActualAugmentV10
import FBAugmentedReindexV4
import Mathlib.Data.Fintype.CardEmbedding
import Lean.Elab.Tactic.Omega

/- Exact integer cardinalities and physical marked/free coordinate gates
   for the singleton-source theorem. No finite-rank enumeration is used. -/
namespace RectangularH3.FBOriginalV24
noncomputable section

/-- The true ordinary source labels and true free A tail positions have
    the precise group-type cardinalities, at all positive d,T. -/
theorem singleton_group_cardinalities {d T N a k:ℕ}
    (hd:0<d) (hT:0<T) (hfit:d*T≤N) (hfree:N-d=a-k) (g0:Fin d) :
    Fintype.card (GroupSourceRows (Fin d) (Fin (T-1)) (Fin (N-d*T)))=N ∧
    Fintype.card (GroupTailRows (Fin d) (Fin (T-1)) (Fin (N-d*T)) g0)=a-k := by
  classical
  have hother:Fintype.card (OtherGroup (Fin d) g0)=d-1:=by
    unfold OtherGroup
    exact Fintype.card_subtype_compl (fun x=>x=g0) |>.trans (by simp)
  have Tplus:T-1+1=T:=by omega
  have dplus:d-1+1=d:=by omega
  have e1:(T-1)+(d-1)*(T-1)=d*(T-1):=by
    calc
      _ = (d-1)*(T-1)+(T-1) := by rw [Nat.add_comm]
      _ = (d-1+1)*(T-1) := by rw [Nat.add_mul,one_mul]
      _ = _ := by rw [dplus]
  have e2:d*(T-1)+d=d*T:=by
    calc
      _ = d*(T-1+1) := by rw [Nat.mul_add,mul_one]
      _ = _ := by rw [Tplus]
  constructor
  · simp only [GroupSourceRows,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,Tplus]
    omega
  · simp only [GroupTailRows,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,hother]
    omega

/-- Exactly the actual free last a−k A coordinates; the group tail
    equivalence is a bijection, not a count standing in for real vectors. -/
def singletonTailActual {d T N a k:ℕ} (g0:Fin d) (ka:k≤a)
    (eq:Fintype.card (GroupTailRows (Fin d) (Fin (T-1)) (Fin (N-d*T)) g0)=a-k) :
    GroupTailRows (Fin d) (Fin (T-1)) (Fin (N-d*T)) g0↪Fin a :=
  (Fintype.equivOfCardEq (eq.trans (Fintype.card_fin _).symm)).toEmbedding.trans
    ⟨fun i:Fin (a-k)=>⟨k+i.val,by omega⟩,by
      intro i j h
      apply Fin.ext
      have e:=congrArg (fun t:Fin a=>t.val) h
      change k+i.val=k+j.val at e
      exact Nat.add_left_cancel e⟩

theorem singletonTailActual_ge {d T N a k:ℕ} (g0:Fin d) (ka:k≤a)
    (eq:Fintype.card (GroupTailRows (Fin d) (Fin (T-1)) (Fin (N-d*T)) g0)=a-k)
    (f:GroupTailRows (Fin d) (Fin (T-1)) (Fin (N-d*T)) g0) :
    k≤(singletonTailActual g0 ka eq f).val := by
  change k≤k+_
  omega

/-- Receiver selection from actual T A coordinates and m B coordinates.
    This is a literal integer injection of the g selected quotient cells. -/
def singletonSelActual {T m g:ℕ} (hT:0<T) (hg:g≤T*m) : Fin g↪(Fin (T-1)⊕Unit)×Fin m :=
  (Fin.castLEEmb hg).trans (Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit]
    rw [Nat.sub_add_cancel (show 1≤T by omega)])).toEmbedding

/-- Mark distinct from the receiver fixed owner can always be chosen in
    k≥2; all selected tail rows are unmarked by construction. -/
theorem singletonOtherMarker {a k:ℕ} (k2:2≤k) (ka:k≤a) (owner:Fin k) :
    ∃ marker:Fin a,marker.val<k ∧ marker.val≠owner.val := by
  by_cases h:owner.val=0
  · refine ⟨⟨1,by omega⟩,?_,?_⟩
    · change 1<k
      omega
    · change 1≠owner.val
      rw [h]
      exact Nat.one_ne_zero
  · refine ⟨⟨0,by omega⟩,?_,?_⟩
    · change 0<k
      omega
    · change 0≠owner.val
      exact Ne.symm h

/-- All chosen receiver cells avoid the genuine fixed mark. The same
    marked A index is used in that receiver radial; only the chosen
    singleton source marker is different. -/
theorem singletonReceiverFixedAvoided {d T N a k m g:ℕ}
    (g0:Fin d) (ka:k≤a)
    (eq:Fintype.card (GroupTailRows (Fin d) (Fin (T-1)) (Fin (N-d*T)) g0)=a-k)
    (hT:0<T) (hg:g≤T*m) (marker:Fin a) (hm:marker.val<k)
    (owner:Fin a) (ho:owner.val<k) (diff:marker≠owner) (b0:Fin m) :
    let tail:=singletonTailActual g0 ka eq
    let ht:∀ f,tail f≠marker:=fun f h=>by have hge:=singletonTailActual_ge g0 ka eq f;rw [h] at hge;omega
    let sel:=singletonSelActual hT hg
    ∀ e, singletonReceiverSelection g0 tail marker ht sel e≠(owner,b0) := by
  classical
  intro tail ht sel e he
  have ha:=congrArg Prod.fst he
  change singletonSelectedA g0 tail marker ht (sel e).1=owner at ha
  rcases h:(sel e).1 with j|u
  · rw [h] at ha
    change tail (.inl j)=owner at ha
    have ge:=singletonTailActual_ge g0 ka eq (.inl j)
    change k≤(tail (.inl j)).val at ge
    rw [ha] at ge
    omega
  · rw [h] at ha
    exact diff ha

#print axioms singleton_group_cardinalities
#print axioms singletonTailActual_ge
#print axioms singletonOtherMarker
#print axioms singletonReceiverFixedAvoided
end
end RectangularH3.FBOriginalV24
