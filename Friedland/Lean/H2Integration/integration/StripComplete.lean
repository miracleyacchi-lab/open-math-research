import MixedWitness

/-! §5 and §6 of the unbalanced-chain paper.
    The right chart is used for the rank witness. At the generic tuple
    returned by the simultaneous diagonal tests, fit the left chart anew,
    preserving the prescribed left matrices and all the donor values. -/
namespace ResearchVerification.Friedland.RectH2.Chain
open LocalParameters WeightedMoments PartialTangent FourierPoles TriangularRightChart
set_option maxHeartbeats 6000000
set_option maxRecDepth 7500

theorem unbalanced_witness {b T q p : ℕ} (h : NarrowChart b T q p) (hu : Unbalanced T p)
    (hsize : LocalSize b T q p) : Witness b T q p := by
  classical
  obtain ⟨K,I,_,_,_,_,l,s,t,hA,hG,hB,hD,hshared⟩ := hsize
  obtain ⟨C,θ,beta,x,z,V,u,_,hx,hn,hV,hi,h0,ha,_,hr⟩ := hshared
  have hg := h.positive_G
  have h₁ : 0 < A b q := h.left_pos
  have h₂ : 0 < B T p := hu.1
  have h₃ := hu.2.2.1
  have h₄ := h.three_a0
  have h₅ := h.free_labels
  unfold a0 at h₄ h₅
  obtain ⟨hq,hb,hp,hT,hs⟩ := signed_identities b T q p
  have hslack := h.slack_nonneg
  have hcap : Fintype.card (Output l)*Fintype.card (Input s) ≤
      Fintype.card (Input l)*Fintype.card (Output s)+p := by
    rw [hA,hD,hG,hB]
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul,Int.natCast_add,Int.natCast_mul,
      Int.toNat_of_nonneg h₁.le,Int.toNat_of_nonneg h₂.le,
      Int.toNat_of_nonneg h₃.le,Int.toNat_of_nonneg hg.le]
    omega
  have hc := endpoint_count l t
  have hz := out_size l
  obtain ⟨g₀⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card (Input l) by omega)
  let U := endpointSet l t
  let w := leftData (assign U (signedColumns l t C) θ)
  refine witness_of_mixed (B:=Output s) (D:=Input s) b T q p h.owners_le
    (by omega) (by omega) (by omega) (by omega) (chosen U) ?_ ?_ g₀ w u hi h0 ?_
  · rw [one_count];unfold U;omega
  · rw [one_count];unfold U;omega
  · apply rank_to_tests w beta x z V u hx hn hV ha
    change Fintype.card (Output l)*Fintype.card (Input s) ≤
      (selectedSum (leftArrays (leftData (assign (endpointSet l t) (signedColumns l t C) θ)))
        beta x z V u).rank + _
    rw [hr,nodes_size,Fintype.card_prod,Fintype.card_prod]
    omega

theorem liftRemaining : LiftRemaining := by
  intro b T q p h hu _ hs
  exact unbalanced_witness h hu hs

theorem narrow_all {b T q p : ℕ} (h : NarrowChart b T q p) : Witness b T q p :=
  apply_local liftRemaining h

theorem strip_all (b c : ℕ) (hb : 5≤b) (hs : b<c)
    (hc : c<2*(b-1)) (hl : 26*b<15*expected b c) (hr : 4*expected b c<7*b) :
    BoundedWitness b c (expected b c) :=
  strip_of_lift liftRemaining b c hb hs hc hl hr

/-- The remaining floor-zero region, after applying §6. -/
def LowerStrip : Prop := ∀ b c : ℕ, 5 ≤ b → b+1<c → c<2*(b-1) →
  let r := expected b c
  5*b<3*r → 15*r≤26*b → 3*r<4*c → 5*c<4*r →
  r < (7*b-4*r)*(4*c-3*r) → ¬ Reversed b c r → BoundedWitness b c r

theorem lower_iff : OutsideSplit ↔ LowerStrip := by
  constructor
  · intro H b c hb hs hc r h₁ h₂ h₃ h₄ h₅ h₆
    refine H b c hb hs hc h₁ ?_ h₃ h₄ h₅ h₆ ?_
    · change 4*r<7*b
      omega
    intro h
    exact (not_lt.mpr h₂) h.1
  · intro H b c hb hs hc r h₁ h₂ h₃ h₄ h₅ h₆ _
    rcases lt_or_ge (26*b) (15*r) with h|h
    · exact strip_all b c hb (by omega) hc h h₂
    exact H b c hb hs hc h₁ h h₃ h₄ h₅ h₆
theorem rect_after_strip :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H2 ↔
    LowerStrip ∧ OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H2_R2.H3 :=
  after_split.trans (and_congr lower_iff Iff.rfl)

#print axioms liftRemaining
#print axioms narrow_all
#print axioms strip_all
#print axioms rect_after_strip
end ResearchVerification.Friedland.RectH2.Chain
