import D8DisjointPoolChoice2018
import D8LinkedIntersection2018
import NormalSum

namespace RectangularH3.D8Representative
open Gale Nodal
open scoped BigOperators

/-- Choose one actual owner septet in each pool. All eight linked tests
take the same raw pair point `z`; no ranks from another frame are used. -/
theorem choose_actual_owners2018
    {R A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (z : Vars A B R → ℂ)
    (s : R) (p : Fin 8 → Fin 8 → Fin 6 ⊕ Unit → R)
    (h : ∀ t, GaleDirect (linkedSlot2018 s (p t))
      (fun i j => (linkedL1920 i j : ℂ)) (Xat z) (Yat z))
    (hd : Module.finrank ℂ (normal z s) ≤ 8) :
    ∃ pick : Fin 8 → Fin 8,
      ∀ F : Forms A B, F ∈ normal z s →
        (∀ t, F ∈ normalSum z (p t (pick t))) → F = 0 := by
  apply choose_one_per_pool_of_finrank_le2018 0 (normal z s) hd
    (fun t i => normalSum z (p t i))
  intro t F hF hN
  have hw (j : Fin 8) : ∃ U : NormalList z (p t j), sumNormals z (p t j) U = F :=
    hN j
  choose W hW using hw
  have hU (j : Fin 8) (i : Fin 6 ⊕ Unit) :
      Ann (Xat z) (Yat z) (p t j i) (fun b a => -(W j i).val (b,a)) := by
    apply (normal_iff z (p t j i) (-(W j i).val)).mp
    exact (normal z (p t j i)).neg_mem (W j i).property
  have hsum (j : Fin 8) (b : B) (a : A) :
      F (b,a) + ∑ k, -(W j k).val (b,a) = 0 := by
    have hv : (∑ k, (W j k).val (b,a)) = F (b,a) := by
      simpa only [sumNormals, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
        using congrFun (hW j) (b,a)
    rw [Finset.sum_neg_distrib, hv, add_neg_cancel]
  have hz := linked_intersection_zero2018 s (p t) (Xat z) (Yat z) (h t)
    (fun b a => F (b,a)) ((normal_iff z s F).mp hF) _ hU hsum
  funext ba
  exact congrFun (congrFun hz ba.1) ba.2

#print axioms choose_actual_owners2018
end RectangularH3.D8Representative
