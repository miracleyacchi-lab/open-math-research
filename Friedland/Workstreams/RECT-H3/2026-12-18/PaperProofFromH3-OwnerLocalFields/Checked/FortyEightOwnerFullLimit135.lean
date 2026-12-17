import FortyEightFullLimit
import FortyEightMinorSupport
import FortyEightCommonOwnerGeneric135

/-! Both the closed rank incidence and the tuple-local evaluation
genericity use the very same coordinate-owner configuration. -/
namespace RectangularH3.FortyEight
open Module Set Topology
variable {I : Type*} [Finite I] {a b r : ℕ}

theorem owner_full_limit135 (H N ρ : I → ℕ) (budget : I → ℝ)
    (outside : ∀ i, Fin (N i) ↪ Fin r)
    (hg : Contact.Generic (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
      ∃ i, FullIncidence (r + H i) (ρ i) (budget i)
        (fun t j k => z (t,Sum.inr j) * z (t,Sum.inl k))
        (fun u k => z (outside i u,Sum.inl k))))
    (owner : Fin r → Fin b) (U : Set (Fin r × Fin a → ℂ))
    (hU : IsOpen U) (hNonempty : U.Nonempty) :
    ∃ x ∈ U, AlgebraicIndependent ℚ x ∧
      ∃ i, 0 < ρ i ∧ ρ i ≤ N i ∧
        ∃ (S : Submodule ℂ (Fin b → Fin a → ℂ)) (A : Matrix (Fin (N i)) (Fin (ρ i)) ℂ),
          finrank ℂ S = r + H i ∧
          (∀ t, (Pi.single (owner t) (fun k => x (t,k)) : Fin b → Fin a → ℂ) ∈ S) ∧
          finrank ℂ (LinearMap.range A.mulVecLin) = ρ i ∧
          (∀ W : Submodule ℂ (Fin (N i) → ℂ), W ≤ LinearMap.range A.mulVecLin →
            ∀ T : Finset (Fin (N i)), (∀ w ∈ W, ∀ u ∉ T, w u = 0) →
            N i * finrank ℂ W ≤ ρ i * T.card) ∧
          (finrank ℂ (incidence S (fun u k => x (outside i u,k)) A) : ℝ) ≤ budget i := by
  obtain ⟨x,hxu,hx⟩ := dense_iff_inter_open.mp rational_generic_dense135 U hU hNonempty
  let z : Fin r × (Fin a ⊕ Fin b) → ℂ :=
    fun u => Sum.elim (fun k => x (u.1,k)) (fun j => if j = owner u.1 then 1 else 0) u.2
  have h := full_limit (fun i => r + H i) N ρ budget
    (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
      fun t j k => z (t,Sum.inr j) * z (t,Sum.inl k))
    (fun i z u k => z (outside i u,Sum.inl k))
    (fun _ _ _ => (continuous_apply _).mul (continuous_apply _))
    (fun _ _ _ => continuous_apply _) hg z
  have he : (fun (t : Fin r) (j : Fin b) (k : Fin a) => z (t,Sum.inr j) * z (t,Sum.inl k)) =
      (fun t => Pi.single (owner t) (fun k => x (t,k))) := by
    funext t j k
    by_cases hj : j = owner t
    · subst j
      simp [z]
    · simp [z,hj]
  rw [he] at h
  obtain ⟨i,hi,hin,S,A,hs,hw,hm,_,hcost⟩ := h
  exact ⟨x,hxu,hx,i,hi,hin,S,A,hs,hw,maximal_rank hm,
    fun W hW T hT => maximal_support hm W hW T hT,hcost⟩

#print axioms owner_full_limit135
end RectangularH3.FortyEight
