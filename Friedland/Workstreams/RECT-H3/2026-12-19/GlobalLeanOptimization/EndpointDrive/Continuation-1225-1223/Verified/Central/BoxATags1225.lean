import ScopeDirectRankBoxes0711
namespace RectangularH3.Backwards107

def BoxAEligible1225 (a b r : ℕ) : Prop :=
  0<r ∧ r<a*b ∧ r≤1343 ∧
  smallRankLow0225 a b r≤smallRankHigh0225 a b r ∧
  L a b+5≤smallRankHigh0225 a b r ∧ 3*b<a*b-r

instance (a b r : ℕ) : Decidable (BoxAEligible1225 a b r) := by
  unfold BoxAEligible1225
  infer_instance

-- Tags 1,2,3 are the exact arithmetic premises of the V24 D,P,U source
-- rows. For remaining source tags the tag alone is not a rank certificate.
def BoxATagPremise1225 (a b r tag : ℕ) : Prop :=
  (tag=1 ∧ (a ∣ 2*r ∨ b ∣ 2*r)) ∨
  (tag=2 ∧ 4*(a*b-r-L a b)≤5*L a b) ∨
  (tag=3 ∧ 2*L a b≤smallRankHigh0225 a b r+5) ∨
  (4≤tag ∧ tag≤9)

instance (a b r tag : ℕ) : Decidable (BoxATagPremise1225 a b r tag) := by
  unfold BoxATagPremise1225
  infer_instance

def boxATagAt1225 (code r : ℕ) : ℕ := (code >>> (4*r)) % 16

def boxAWidthCheck1225 (a b code : ℕ) : Bool :=
  (List.range (min 1344 (a*b))).all fun r =>
    decide (BoxAEligible1225 a b r → BoxATagPremise1225 a b r (boxATagAt1225 code r))

theorem boxAWidthCheck_sound1225 {a b code : ℕ} (h : boxAWidthCheck1225 a b code = true)
    {r : ℕ} (hr : BoxAEligible1225 a b r) :
    BoxATagPremise1225 a b r (boxATagAt1225 code r) := by
  have hR : r < min 1344 (a*b) := by
    exact lt_min (by have := hr.2.2.1; omega) hr.2.1
  have hn := (List.all_eq_true.mp h) r (List.mem_range.mpr hR)
  exact of_decide_eq_true hn hr

/-- The arithmetic classifier is consumed only with actual geometry for
each paper tag; it never interprets a source tag as a rank assertion. -/
theorem boxAWidthGrid_of_tags1225 (P : Scope) {a b code : ℕ}
    (h : boxAWidthCheck1225 a b code = true)
    (supply : ∀ r, BoxAEligible1225 a b r →
      P a b (smallRankHigh0225 a b r) →
      BoxATagPremise1225 a b r (boxATagAt1225 code r) →
      GridSpan a b (smallRankHigh0225 a b r) r) :
    ∀ r, BoxAEligible1225 a b r → P a b (smallRankHigh0225 a b r) →
      GridSpan a b (smallRankHigh0225 a b r) r := by
  intro r hr hp
  exact supply r hr hp (boxAWidthCheck_sound1225 h hr)

/-- Exact first disjunct of DirectFiniteRankBoxInputs0711.
The top, expected rank, and Scope argument are unchanged. -/
def DirectFirstRankBoxInputs1225 (P : Scope) : Prop :=
  ∀ a b r, 13≤a → a≤24 → a≤b → b≤64 → BoxAEligible1225 a b r →
    P a b (smallRankHigh0225 a b r) → GridSpan a b (smallRankHigh0225 a b r) r

theorem direct_first_rank_box_of_tags1225 (P : Scope) (code : ℕ → ℕ → ℕ)
    (hcheck : ∀ a b, 13≤a → a≤24 → a≤b → b≤64 → boxAWidthCheck1225 a b (code a b)=true)
    (hD : ∀ a b r, 13≤a → a≤24 → a≤b → b≤64 → BoxAEligible1225 a b r →
      P a b (smallRankHigh0225 a b r) → (a∣2*r ∨ b∣2*r) →
      GridSpan a b (smallRankHigh0225 a b r) r)
    (hP : ∀ a b r, 13≤a → a≤24 → a≤b → b≤64 → BoxAEligible1225 a b r →
      P a b (smallRankHigh0225 a b r) → 4*(a*b-r-L a b)≤5*L a b →
      GridSpan a b (smallRankHigh0225 a b r) r)
    (hU : ∀ a b r, 13≤a → a≤24 → a≤b → b≤64 → BoxAEligible1225 a b r →
      P a b (smallRankHigh0225 a b r) → 2*L a b≤smallRankHigh0225 a b r+5 →
      GridSpan a b (smallRankHigh0225 a b r) r)
    (hOther : ∀ a b r, 13≤a → a≤24 → a≤b → b≤64 → BoxAEligible1225 a b r →
      P a b (smallRankHigh0225 a b r) →
      4≤boxATagAt1225 (code a b) r → boxATagAt1225 (code a b) r≤9 →
      GridSpan a b (smallRankHigh0225 a b r) r) :
    DirectFirstRankBoxInputs1225 P := by
  intro a b r ha hA hb hB hr hp
  rcases boxAWidthCheck_sound1225 (hcheck a b ha hA hb hB) hr with
    ⟨_,hd⟩|⟨_,hPp⟩|⟨_,hu⟩|⟨hl,hh⟩
  · exact hD a b r ha hA hb hB hr hp hd
  · exact hP a b r ha hA hb hB hr hp hPp
  · exact hU a b r ha hA hb hB hr hp hu
  · exact hOther a b r ha hA hb hB hr hp hl hh

#print axioms direct_first_rank_box_of_tags1225

#print axioms boxAWidthCheck_sound1225
#print axioms boxAWidthGrid_of_tags1225
end RectangularH3.Backwards107
