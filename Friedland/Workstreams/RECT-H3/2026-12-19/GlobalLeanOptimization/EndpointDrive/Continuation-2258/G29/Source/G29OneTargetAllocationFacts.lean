import G29OneTargetAllocationAll

namespace RectangularH3.G29OneTarget

theorem donor_labels (i : Fin 25) :
    roster[i.val]!.toList.flatMap (fun G => List.range' G.start G.coords.size)
      = List.range (M i.val) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (all_donors_checked i)).1

theorem group_legal (i : Fin 25) (G : Group) (h : G ∈ roster[i.val]!) :
    (G.receiver<25 ∧ G.receiver≠i.val ∧ G.receiver≠next i.val ∧
      d i.val+1≤G.coords.size ∧ G.coords.size≤ell G.receiver ∧
      K G.receiver≤M (next i.val)) ∧
    (∀ v ∈ G.coords, v<ell G.receiver) ∧ unique G.coords.toList = true := by
  have a := Array.all_eq_true_iff_forall_mem.mp
    (Bool.and_eq_true_iff.mp (all_donors_checked i)).2 G h
  have h1 := Bool.and_eq_true_iff.mp a
  have h2 := Bool.and_eq_true_iff.mp h1.1
  exact ⟨of_decide_eq_true h2.1,
    fun v hv => of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp h2.2 v hv), h1.2⟩

def loads (g : Nat) : List Nat :=
  (List.range (ell g)).map fun v =>
    (((receiverItems g).filter fun t => t.1 == v).map fun t => 1+t.2).sum

theorem receiver_budget (g : Fin 25) :
    (0 < X g.val ∧ X g.val ≤ ((receiverItems g.val).map Prod.snd).sum ∧
      (receiverItems g.val).length ≤ N g.val ∧
      K g.val * ell g.val - (loads g.val).sum ≤ N g.val - (receiverItems g.val).length) ∧
    (∀ w ∈ loads g.val, w≤K g.val) := by
  have b := Bool.and_eq_true_iff.mp (all_receivers_checked g)
  exact ⟨of_decide_eq_true b.1,
    fun w hw => of_decide_eq_true (List.all_eq_true.mp b.2 w hw)⟩

theorem cyclic_dimensions (i : Fin 25) :
    (M i.val = 24 ∨ M i.val = 25) ∧
    (K i.val = 22 ∨ K i.val = 23) ∧
    (d i.val = 1 ∨ d i.val = 2) ∧
    (ell i.val = 26 ∨ ell i.val = 27) ∧
    (X i.val = 13 ∨ X i.val = 39 ∨ X i.val = 61) := by
  have h : ∀ j : Fin 25,
      (M j.val = 24 ∨ M j.val = 25) ∧
      (K j.val = 22 ∨ K j.val = 23) ∧
      (d j.val = 1 ∨ d j.val = 2) ∧
      (ell j.val = 26 ∨ ell j.val = 27) ∧
      (X j.val = 13 ∨ X j.val = 39 ∨ X j.val = 61) := by decide +kernel
  exact h i

#print axioms cyclic_dimensions
#print axioms donor_labels
#print axioms group_legal
#print axioms receiver_budget
end RectangularH3.G29OneTarget
