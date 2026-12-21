import D8ChooseActualOwners2018
import D8LinkedDirectOwner2018

namespace RectangularH3.D8Representative
open Gale Nodal
open scoped BigOperators

private theorem eval_row2018 (v : LinkedIndex1920 → ℂ) (t : Fin 8) :
    (∑ j, (linkedL1920 t j : ℂ) * v j) =
      v (.inl ()) + ∑ j : Fin 6 ⊕ Unit, v (.inr (t,j)) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]
  simp only [linkedL1920, Int.cast_one, one_mul]
  have hc (i : Fin 8) :
      (∑ j : Fin 6 ⊕ Unit, ((if i=t then 1 else 0 : ℤ) : ℂ) * v (.inr (i,j))) =
        if i=t then ∑ j : Fin 6 ⊕ Unit, v (.inr (i,j)) else 0 := by
    by_cases hi : i=t <;> simp [hi]
  simp_rw [hc]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

/-- Evaluates the selected 57-slot test at the *same* raw point where all
linked tests hold. The label-map injectivity is separately supplied by
the disjoint physical pool layout, not assumed for the linked tests. -/
theorem selected_gale2018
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
    exact (eval_row2018 (fun j => F j b a) i).symm.trans (he i b a)
  have hU (i : Fin 8) (j : Fin 6 ⊕ Unit) :
      (fun ba : B × A => -(F (.inr (i,j)) ba.1 ba.2)) ∈ normal z (p i (pick i) j) := by
    have hn := (normal_iff z (p i (pick i) j) _).mpr (hF (.inr (i,j)))
    exact (normal z (p i (pick i) j)).neg_mem hn
  have hS (i : Fin 8) : G ∈ normalSum z (p i (pick i)) := by
    refine ⟨fun j => ⟨_, hU i j⟩, ?_⟩
    funext ⟨b,a⟩
    simp only [sumNormals, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
    rw [Finset.sum_neg_distrib]
    calc
      -(∑ j, F (.inr (i,j)) b a) = G (b,a) - (G (b,a) + ∑ j, F (.inr (i,j)) b a) := by
        simp [sub_add_eq_sub_sub]
      _ = G (b,a) := by rw [hRow, sub_zero]
  have h0 := hp G hG hS
  have hz (b : B) (a : A) : G (b,a) = 0 := congrFun h0 (b,a)
  rcases t with u|⟨i,j⟩
  · cases u
    funext b a
    exact hz b a
  · have hd := linked_owner_direct2018 (linkedSlot2018 s (p i)) (Xat z) (Yat z)
        (h i) (pick i)
    apply hd (fun k => F (.inr (i,k))) (fun k => hF (.inr (i,k))) _ j
    intro b a
    simpa only [hz b a, zero_add] using hRow i b a

#print axioms selected_gale2018
end RectangularH3.D8Representative
