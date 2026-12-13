import ResearchVerification.Friedland.H2AnchorEquivalence

/-! Submission-facing mathematical cuts of the retained square H2
proof. These are candidate implication proofs, not registered
Left to Solve reductions. They contain no heavy finite certificate
imports. The bounded-grid witness and all original quantifiers stay
in H2Exact and BoundedSquare. -/
namespace ResearchVerification.Friedland.SquareH2.SubmissionCuts

open SquareWidthAnchors

def EvenCase : Prop :=
  ∀ a m : ℕ,8≤a → a%2=0 → a≤m → BoundedSquare a m

def SmallOddCase : Prop :=
  ∀ a m : ℕ,(a=9 ∨ a=11 ∨ a=13) → a≤m → BoundedSquare a m

def LargeOddCase : Prop :=
  ∀ a m : ℕ,15≤a → a%2=1 → a≤m → BoundedSquare a m

/-- Three children suffice. The original three- and four-axis
theorems are reused and the excluded axes are not silently added. -/
theorem exact_of_three_cases (heven : EvenCase) (hsmall : SmallOddCase)
    (hlarge : LargeOddCase) : H2AnchorEquivalence.H2Exact := by
  intro a m ha hm _ hex h5 h6 h7
  by_cases h3 : a=3
  · subst a
    exact ThreeSliceAllWidths.official_three m hm hex
  by_cases h4 : a=4
  · subst a
    exact FourSliceReused.official_four m hm
  have h8 : 8≤a := by omega
  by_cases he : a%2=0
  · exact heven a m h8 he hm
  have ho : a%2=1 := by omega
  by_cases hs : a<15
  · exact hsmall a m (by omega) hm
  · exact hlarge a m (by omega) ho hm

/-- Four mathematical regions from the existing even-axis proof. -/
theorem even_of_four_cases
    (hsmall : ∀ a m : ℕ,8≤a → a≤20 → a%2=0 → a≤m → BoundedSquare a m)
    (hfar : ∀ a m : ℕ,22≤a → a%2=0 → 2*a≤m → BoundedSquare a m)
    (hfinite : ∀ a m : ℕ,22≤a → a<40 → a%2=0 →
      a≤m → m<2*a → BoundedSquare a m)
    (hnear : ∀ a m : ℕ,40≤a → a%2=0 → a≤m → m<2*a → BoundedSquare a m) :
    EvenCase := by
  intro a m ha he hm
  by_cases h : a≤20
  · exact hsmall a m ha h he hm
  have h22 : 22≤a := by omega
  by_cases hf : 2*a≤m
  · exact hfar a m h22 he hf
  by_cases hn : a<40
  · exact hfinite a m h22 hn he hm (by omega)
  · exact hnear a m (by omega) he hm (by omega)

/-- Three first-axis groups; the actual finite anchors and width
growth are provided by the already retained small-odd proof. -/
theorem small_odd_of_three_cases
    (h9 : ∀ m : ℕ,9≤m → BoundedSquare 9 m)
    (h11 : ∀ m : ℕ,11≤m → BoundedSquare 11 m)
    (h13 : ∀ m : ℕ,13≤m → BoundedSquare 13 m) : SmallOddCase := by
  intro a m ha hm
  rcases ha with rfl|rfl|rfl
  · exact h9 m hm
  · exact h11 m hm
  · exact h13 m hm

/-- Four mathematical regions from the existing large-odd proof. -/
theorem large_odd_of_four_cases
    (hsmall : ∀ a m : ℕ,15≤a → a≤25 → a%2=1 → a≤m → BoundedSquare a m)
    (hfar : ∀ a m : ℕ,27≤a → a%2=1 → 2*a≤m → BoundedSquare a m)
    (hfinite : ∀ a m : ℕ,27≤a → a<39 → a%2=1 →
      a≤m → m<2*a → BoundedSquare a m)
    (hnear : ∀ a m : ℕ,39≤a → a%2=1 → a≤m → m<2*a → BoundedSquare a m) :
    LargeOddCase := by
  intro a m ha ho hm
  by_cases h : a≤25
  · exact hsmall a m ha h ho hm
  have h27 : 27≤a := by omega
  by_cases hf : 2*a≤m
  · exact hfar a m h27 ho hf
  by_cases hn : a<39
  · exact hfinite a m h27 hn ho hm (by omega)
  · exact hnear a m (by omega) ho hm (by omega)

#print axioms exact_of_three_cases
#print axioms even_of_four_cases
#print axioms small_odd_of_three_cases
#print axioms large_odd_of_four_cases
end ResearchVerification.Friedland.SquareH2.SubmissionCuts
