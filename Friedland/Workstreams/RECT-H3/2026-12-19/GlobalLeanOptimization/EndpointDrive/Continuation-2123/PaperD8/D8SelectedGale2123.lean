import D8ChooseActualOwners2018
import D8LinkedDirectOwner2018
import D8SelectedRow2123
import D8SelectedNormalSum2123

namespace RectangularH3.D8Representative
open Gale Nodal
open scoped BigOperators

/-- Evaluates the selected 57-slot test at the *same* raw point where all
linked tests hold. The label-map injectivity is separately supplied by
the disjoint physical pool layout, not assumed for the linked tests. -/
theorem selected_gale2123
    {R A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (z : Vars A B R → ℂ)
    (s : R) (p : Fin 8 → Fin 8 → Fin 6 ⊕ Unit → R)
    (h : ∀ t, GaleDirect (linkedSlot2018 s (p t))
      (fun i j => (linkedL1920 i j : ℂ)) (Xat z) (Yat z))
    (hd : Module.finrank ℂ (normal z s) ≤ 8) :
    ∃ pick : Fin 8 → Fin 8,
      GaleDirect (linkedSlot2018 s (fun t => p t (pick t)))
        (fun i j => (linkedL1920 i j : ℂ)) (Xat z) (Yat z) := by
  obtain ⟨pick, hp⟩ := choose_actual_owners2018 z s p h hd
  refine ⟨pick, ?_⟩
  intro F hF he t
  let G : Forms A B := fun ba => F (.inl ()) ba.1 ba.2
  have hG : G ∈ normal z s := (normal_iff z _ _).mpr (hF (.inl ()))
  have hRow (i : Fin 8) (b : B) (a : A) :
      G (b,a) + ∑ j : Fin 6 ⊕ Unit, F (.inr (i,j)) b a = 0 := by
    exact (eval_selected_row2123 (fun j => F j b a) i).symm.trans (he i b a)
  have hS (i : Fin 8) : G ∈ normalSum z (p i (pick i)) :=
    normalSum_of_balance2123 z (p i (pick i)) G (fun j => F (.inr (i,j)))
      (fun j => (normal_iff z (p i (pick i) j) _).mpr (hF (.inr (i,j)))) (hRow i)
  have h0 := hp G hG hS
  have hz (b : B) (a : A) : G (b,a) = 0 := congrFun h0 (b,a)
  rcases t with u|⟨i,j⟩
  · cases u
    funext b a
    exact hz b a
  · have hd := linked_owner_direct2018 (linkedSlot2018 s (p i)) (Xat z) (Yat z)
        (h i) (pick i)
    have hR (b : B) (a : A) : (∑ k : Fin 6 ⊕ Unit, F (.inr (i,k)) b a) = 0 := by
      simpa only [hz b a, zero_add] using hRow i b a
    exact hd (fun k => F (.inr (i,k))) (fun k => hF (.inr (i,k))) hR j

#print axioms selected_gale2123
end RectangularH3.D8Representative
