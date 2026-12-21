import NormalSum

namespace RectangularH3.D8Representative
open Gale Nodal
open scoped BigOperators

theorem normalSum_of_balance2123
    {R A B S : Type*} [Fintype A] [Fintype B] [Fintype S] [DecidableEq A] [DecidableEq B]
    (z : Vars A B R → ℂ) (s : S → R) (G : Forms A B) (V : S → B → A → ℂ)
    (hN : ∀ j, (fun ba : B × A => V j ba.1 ba.2) ∈ normal z (s j))
    (hRel : ∀ b a, G (b,a) + ∑ j, V j b a = 0) :
    G ∈ normalSum z s := by
  refine ⟨fun j => ⟨fun ba => -(V j ba.1 ba.2), (normal z (s j)).neg_mem (hN j)⟩, ?_⟩
  funext ⟨b,a⟩
  simp only [sumNormals,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply]
  rw [Finset.sum_neg_distrib]
  exact (eq_neg_of_add_eq_zero_left (hRel b a)).symm

#print axioms normalSum_of_balance2123
end RectangularH3.D8Representative
