import ContactProbeOpen
import Mathlib.Data.Fintype.Sum

/-! Use the explicit detector as a subset of any longer shared list. -/
namespace RectangularH3.Contact

theorem moment_count {a b : ℕ} (h : 3 ≤ a+b) :
    Fintype.card (MomentLabel a b) = 2*(a+b-2) := by
  simp only [MomentLabel,Fintype.card_sum,Fintype.card_fin]
  omega

theorem joint_detector_of_card {R : Type*} [Fintype R] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : 3 ≤ a+b) (hr : 2*(a+b-2) ≤ Fintype.card R)
    {P : ProbeParams a b R → Prop} (hP : Generic P) :
    ∃ z : ProbeParams a b R, P z ∧ DetectsMinorCone z := by
  classical
  obtain ⟨e⟩ : Nonempty (MomentLabel a b ↪ R) :=
    Function.Embedding.nonempty_of_card_le ((moment_count hs).trans_le hr)
  obtain ⟨t,ht⟩ := moment_config_detects ha hb hs
  let s : MomentLabel a b × (Fin a ⊕ Fin b) ↪ R × (Fin a ⊕ Fin b) :=
    ⟨fun p => (e p.1,p.2),by
      intro p q h
      have h₁ : e p.1 = e q.1 := congrArg (fun z : R × (Fin a ⊕ Fin b) => z.1) h
      have h₂ : p.2 = q.2 := congrArg (fun z : R × (Fin a ⊕ Fin b) => z.2) h
      exact Prod.ext (e.injective h₁) h₂⟩
  let z : ProbeParams a b R := Function.extend s t (fun _=>0)
  have hz : DetectsMinorCone z := by
    intro M hM hm
    apply ht M hM
    funext r
    have h := congrFun hm (e r)
    change (∑ p : Fin a × Fin b, z (e r,.inl p.1) * z (e r,.inr p.2) * M p) = 0 at h
    change (∑ p : Fin a × Fin b, t (r,.inl p.1) * t (r,.inr p.2) * M p) = 0
    have ht' (j : Fin a ⊕ Fin b) : z (e r,j) = t (r,j) :=
      s.injective.extend_apply t (fun _=>0) (r,j)
    simpa only [ht'] using h
  obtain ⟨x,hx,hq⟩ := hP.meets_euclidean
    {p : ProbeParams a b R | DetectsMinorCone p} detects_open ⟨z,hz⟩
  exact ⟨x,hq,hx⟩

#print axioms joint_detector_of_card
end RectangularH3.Contact
