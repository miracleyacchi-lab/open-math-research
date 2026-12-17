import FortyEightOwnerJoint136
import FortyEightOwnerPost136
import FortyEightOwnerFullLimit135
import Mathlib.Topology.Algebra.MvPolynomial

/-! Glue the balanced limit and post-specialization estimate at one
literal owner configuration. -/
namespace RectangularH3.FortyEight
open Matrix Set Module
noncomputable section
variable {I : Type*} [Finite I] {a b r n q q₀ a₀ Q : ℕ}

theorem no_owner_mixed_incidence136
    (hb : 0<b) (hnb : n+1≤b)
    (m : Fin b → ℕ) (e : Roster136 m ≃ Fin r) (hm : ∀ j, m j+q≤a)
    (ha : a₀ ≤ a) (hq : q₀ ≤ q) (hq₀ : 0<q₀) (ha₀ : 0<a₀)
    (hQ : ∀ j, a-m j≤Q)
    (H N ρ : I → ℕ) (budget : I → ℝ)
    (outside : ∀ i, Fin (N i) ↪ Fin r)
    (hT : ∀ i, 0<ρ i → ρ i≤N i →
      0 < sampleTstar133 (n+1) b ((lowChoices132 (n+1) q₀ a₀).card : ℝ)
        ((lowChoices132 n q₀ a₀).card : ℝ) (H i) (N i))
    (hExit : ∀ i, 0<ρ i → ρ i≤N i →
      ¬ MixedNecessary134 (n+1) (ρ i : ℝ) (distinctProbability133 ℝ (n+1) b)
        (sampleTstar133 (n+1) b ((lowChoices132 (n+1) q₀ a₀).card : ℝ)
          ((lowChoices132 n q₀ a₀).card : ℝ) (H i) (N i))
        ((((n+1 : ℕ):ℝ)/b)*(Q : ℝ)*(H i)) (budget i/((b:ℝ)*ρ i))) :
    ¬ Contact.Generic (fun z : Fin r × (Fin a ⊕ Fin b) → ℂ =>
      ∃ i, FullIncidence (r + H i) (ρ i) (budget i)
        (fun t j k => z (t,Sum.inr j) * z (t,Sum.inl k))
        (fun u k => z (outside i u,Sum.inl k))) := by
  intro hInc
  let owner : Fin r → Fin b := fun i => (e.symm i).1
  let roster (j) (i : Fin (m j)) : Fin r := e ⟨j,i⟩
  have ho (j i) : owner (roster j i) = j := by simp [owner, roster]
  have hsum : ∑ j, m j = r := by
    have h := Fintype.card_congr e
    simpa only [Roster136, Fintype.card_sigma, Fintype.card_fin] using h
  obtain ⟨p,hpn,hp⟩ := owner_joint_generic136 m e.toEmbedding hm
  let U : Set (Fin r × Fin a → ℂ) := {z | MvPolynomial.eval z p ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (MvPolynomial.continuous_eval _)
  have hNon : U.Nonempty := (complex_eval_dense135 p hpn).nonempty
  obtain ⟨z,hzU,hz,i,hi,hin,S,A,hS,hr,hrank,hsupport,hbudget⟩ :=
    owner_full_limit135 H N ρ budget outside hInc owner U hU hNon
  obtain ⟨hli,f,hf,hg⟩ := hp z hzU
  exact hExit i hi hin (owner_post_specialization136 hb hnb (hi.trans_le hin) hi
    m hsum owner (outside i) roster ho z hz hli S hS hr A hrank hsupport (budget i)
    hbudget f hf hg ha hq hq₀ ha₀ hQ (hT i hi hin))

#print axioms no_owner_mixed_incidence136
end
end RectangularH3.FortyEight
