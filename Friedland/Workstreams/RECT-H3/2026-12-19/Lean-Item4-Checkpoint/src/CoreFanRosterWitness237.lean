import CoreFanRosterGlue234
import CoreFanActualRoster235

/-! Public shape of the assembled h=q chart: one real point-list seed
(over ℂ), the ordered gluing result, and exact dimension reindexings.
No individual rank gate has been assumed without a named premise. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
open scoped BigOperators
noncomputable section

theorem fan_size_sum237 {A C : ℕ} (e : FanVertex230 × FanVertex230) (f : FanVertex230 → ℕ) :
    Fintype.card ((g : FanGroup231 A C) × Fin (f (fanGroupVertex231 e g))) =
      A*f e.1+C*f e.2 := by
  rw [Fintype.card_sigma,Fintype.sum_sum_type]
  change (∑ _i : Fin A, Fintype.card (Fin (f e.1))) +
    (∑ _i : Fin C, Fintype.card (Fin (f e.2))) = _
  simp only [Fintype.card_fin,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

structure FanRosterWitness237 (r : Fin 6) (B E : ℕ) where
  e : FanVertex230 × FanVertex230
  he : e ∈ fanEdges230 (fanVertices230 r)
  A : ℕ
  C : ℕ
  w : ((g : FanGroup231 A C) × fanRaw234 r e g) → ℂ
  wide : ((g : FanGroup231 A C) × Fin (fanWidth234 e g)) ≃ Fin B
  quotient : ((g : FanGroup231 A C) × Fin (fanQuotient234 r e g)) ≃ Fin E
  marks : ((g : FanGroup231 A C) × Fin (fanCount234 r e g)) ≃ Fin (fanFirst230 r*B-E)
  valid : ∀ g : FanGroup231 A C,
    fanValid234 (fanFirst230 r) (fanHeight230 r+2) (fanWidth234 e g) (fanQuotient234 r e g)
      (fan_cert_vertex_data230 _ _ (fan_group_vertex_mem234 he g)).2 (fun i => w ⟨g,i⟩)
  vanishing : ∀ β, LiteralCotangent149 (fanRosterGeometry234 he w) (fanHeight230 r+2) β → β=0

theorem fan_roster_from_bounds237 (r : Fin 6) (B d E : ℕ)
    (heq : E=(fanHeight230 r-1)*B+d) (hi : d≤B)
    (lo : r.val=5 → B≤4*d)
    (cert : ∀ i : Fin fanReceiptKeys232.length, fanRankGate234 (fanReceiptKeys232.get i))
    (valid : ∀ u ∈ fanVertices230 r, ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h)) :
    Nonempty (FanRosterWitness237 r B E) := by
  let e := fanBracket231 r B d
  have he : e ∈ fanEdges230 (fanVertices230 r) := (fan_bracket231 r B d hi lo).1
  obtain ⟨A,C,_,_,hw,hQ,hm,_⟩ := fan_multiplicities231 r B d E heq hi lo
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨w,hV,hZero⟩ := (fan_roster_glue234 (A := A) (C := C) he cert valid).nonempty
  refine ⟨⟨e,he,A,C,w, Fintype.equivFinOfCardEq ?_, Fintype.equivFinOfCardEq ?_,
    Fintype.equivFinOfCardEq ?_,hV,hZero⟩⟩
  · exact (fan_size_sum237 e Prod.fst).trans hw
  · exact (fan_size_sum237 e (fanDim230 r)).trans hQ
  · exact (fan_size_sum237 e (fun u => fanFirst230 r*u.1-fanDim230 r u)).trans hm

theorem fan_actual_roster237 {a b c q : ℕ} (s : Strict a b c)
    (ha : 13≤a) (ha' : a≤24) (hb : 600≤b) (hc : 2*L a b≤c+5)
    (he : 3*b<deficit a b c)
    (hq : (q : ℤ) = ⌈((deficit a b c : ℕ) : ℝ) / L a b +
      max 0 ((L a b : ℝ) / ((c : ℝ) - L a b) - 1)⌉)
    (hh : (deficit a b c + (b-(q+2))-1)/(b-(q+2))=q)
    (cert : ∀ i : Fin fanReceiptKeys232.length, fanRankGate234 (fanReceiptKeys232.get i))
    (valid : ∀ r u, u ∈ fanVertices230 r → ∀ h : fanDim230 r u ≤ fanFirst230 r*u.1,
       Contact.Generic (fanValid234 (fanFirst230 r) (fanHeight230 r+2) u.1 (fanDim230 r u) h)) :
    let r := fanChooseRow235 q b
    fanHeight230 r=q ∧ Nonempty (FanRosterWitness237 r (b-(q+2)) (deficit a b c)) := by
  obtain ⟨hr,heq,hi,lo⟩ := fan_actual_equal235 s ha ha' hb hc he hq hh
  exact ⟨hr,fan_roster_from_bounds237 _ _ _ _ heq hi lo cert (valid _)⟩

#print axioms fan_actual_roster237
end
end RectangularH3.FortyEight.SmallWide
