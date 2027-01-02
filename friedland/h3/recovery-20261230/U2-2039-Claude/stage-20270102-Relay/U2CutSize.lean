import U2AnchorCut
namespace RectangularH3.U2Jan.Relay.Plan
open Finset Compact
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 40000
set_option Elab.async false
variable {a d : ℕ} (u : Relay.Plan a)
def hits (a : ℕ) (T : Finset (Fin a)) :=
  ∑ i∈T, ((if next59 i∈T then 1 else 0)+(if A i∈T ∨ B i∈T then 1 else 0))
def pass (a : ℕ) := ∀T : Finset (Fin a), 3≤T.card → hits a T≤3*(T.card-2)+(if a≤6 then 1 else 0)
instance (a : ℕ) : Decidable (pass a) := by unfold pass;infer_instance
theorem small_graph (lo : 5≤a) (hi : a≤8) : pass a := by
  interval_cases a <;> decide +kernel

def emit (j : Fin a) (t : Bool) := (univ : Finset (Fin (u.h j))).image
    (fun q => (⟨j,q,t⟩ : u.Link))
def zone (T : Finset (Fin a)) (j : Fin a) :=
  (if next59 j∈T then u.emit j false else ∅) ∪ (if A j∈T ∨ B j∈T then u.emit j true else ∅)

theorem inside (T : Finset (Fin a)) : u.internal T ⊆ T.biUnion (u.zone T) := by
  rintro ⟨j,q,t⟩ h
  obtain ⟨_,hj,dest⟩ := mem_filter.mp h
  refine mem_biUnion.mpr ⟨j,hj,?_⟩
  cases t
  · change next59 j∈T at dest
    rw [zone,if_pos dest]
    exact mem_union_left _ (mem_image.mpr ⟨q,mem_univ _,rfl⟩)
  change (if q.val<u.v j then A j else B j)∈T at dest
  have dest' : A j∈T ∨ B j∈T := by split at dest <;> simp [dest]
  rw [zone,if_pos dest']
  exact mem_union_right _ (mem_image.mpr ⟨q,mem_univ _,rfl⟩)

theorem internal_le (T : Finset (Fin a)) (hd : ∀j,u.h j≤d) :
    (u.internal T).card ≤ hits a T*d := by
  refine (card_le_card (u.inside T)).trans (card_biUnion_le.trans ?_)
  rw [hits,sum_mul]
  apply sum_le_sum
  intro j _
  have lim (t : Bool) : (u.emit j t).card ≤ d :=
    card_image_le.trans (by simpa using hd j)
  unfold zone
  refine (card_union_le _ _).trans ?_
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · split <;> simp [lim]
  split <;> simp [lim]

theorem no_loop (h : u.Link) : u.target h≠h.1 := by
  obtain ⟨t,e,_,n,_⟩ := u.distinct h.1
  unfold target
  split_ifs <;> assumption

theorem one (g : Fin a) : u.internal {g}=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro h hh
  obtain ⟨_,a,b⟩ := mem_filter.mp hh
  exact u.no_loop h ((mem_singleton.mp b).trans (mem_singleton.mp a).symm)

#print axioms small_graph
#print axioms internal_le
end
end RectangularH3.U2Jan.Relay.Plan
