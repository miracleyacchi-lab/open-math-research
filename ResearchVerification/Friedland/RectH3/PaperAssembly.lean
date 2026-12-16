import ResearchVerification.Friedland.RectH3.PlateauProjection

/-! Logical partition of the unified RECT-H3 manuscript (406860f).
Every unformalized geometric input is an explicit proposition, not a
new axiom or an unconditional proof claim. The coverage and the final
connection to the literal grid target are what this module proves. -/
namespace ResearchVerification.Friedland.RectH3.PaperAssembly

open PlateauProjection

def Strict (a b c : ℕ) : Prop :=
  4 ≤ a ∧ a ≤ b ∧ b < c ∧ c < (a-1)*(b-1)

def E (a b c : ℕ) : ℕ := a*b-expected a b c

def Covers (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b c, Strict a b c → P a b c → ComplexWitness a b c (expected a b c)

/-- Exact gates in Sections 4–5 of the fixed manuscript. No inhabitant
is supplied here. Each field must be discharged from its fixed proof. -/
structure PaperInputs : Prop where
  short : Covers (fun a b c => c ≤ L a b)
  gaps : Covers (fun a b c => L a b < c ∧ c ≤ L a b+4)
  third : Covers (fun a b c => E a b c ≤ 3*b)
  four : Covers (fun a _ _ => a=4)
  five : Covers (fun a _ _ => a=5)
  six : Covers (fun a _ _ => a=6)
  sevenEight : Covers (fun a _ _ => 7 ≤ a ∧ a ≤ 8)
  nineTen : Covers (fun a _ _ => 9 ≤ a ∧ a ≤ 10)
  eleven : Covers (fun a _ _ => a=11)
  twelve : Covers (fun a _ _ => a=12)
  seamWide : Covers (fun a b _ => 13 ≤ a ∧ a ≤ 24 ∧ 65 ≤ b)
  smallLower : Covers (fun a b c =>
    13 ≤ a ∧ a ≤ 24 ∧ b ≤ 64 ∧ L a b+5 ≤ c ∧ c ≤ 2*L a b-6 ∧ 3*b < E a b c)
  smallUpper35 : Covers (fun a b c =>
    13 ≤ a ∧ a ≤ 24 ∧ 35 ≤ b ∧ b ≤ 64 ∧
      L a b+5 ≤ c ∧ 2*L a b-5 ≤ c ∧ 3*b < E a b c)
  smallUpper34 : Covers (fun a b c =>
    13 ≤ a ∧ a ≤ 24 ∧ b ≤ 34 ∧
      L a b+5 ≤ c ∧ 2*L a b-5 ≤ c ∧ 3*b < E a b c)
  middleOuter : Covers (fun a b _ => 25 ≤ a ∧ a ≤ 47 ∧ 400*a ≤ b)
  middleBraid : Covers (fun a b c =>
    25 ≤ a ∧ a ≤ 47 ∧ 4*a ≤ b ∧ b < 400*a ∧
      L a b+5 ≤ c ∧ c-L a b ≤ b ∧ 3*b < E a b c)
  middleProjective : Covers (fun a b c =>
    25 ≤ a ∧ a ≤ 47 ∧ 4*a ≤ b ∧ b < 400*a ∧
      L a b+5 ≤ c ∧ b < c-L a b ∧ 3*b < E a b c)
  middleCentered : Covers (fun a b c =>
    25 ≤ a ∧ a ≤ 47 ∧ b < 4*a ∧
      L a b+5 ≤ c ∧ c ≤ 2*L a b-6 ∧ 3*b < E a b c)
  middleUpper47 : Covers (fun a b c =>
    25 ≤ a ∧ a ≤ 47 ∧ b < 4*a ∧
      L a b+5 ≤ c ∧ 2*L a b-5 ≤ c ∧ 3*b < E a b c)
  fortyEight : Covers (fun a _ _ => 48 ≤ a)

/-- Exact integer exhaustion, independent of replayed case counts. In
particular the endpoints 34/35, 64/65, 2L-6/2L-5, 24/25 and 47/48
are adjacent, and all early c and E gates are resolved first. -/
theorem complex_from_paper (h : PaperInputs) : H3Complex := by
  intro a b c ha hab hbc hc
  have hs : Strict a b c := ⟨ha,hab,hbc,hc⟩
  by_cases hshort : c ≤ L a b
  · exact h.short a b c hs hshort
  by_cases hgap : c ≤ L a b+4
  · exact h.gaps a b c hs ⟨by omega,hgap⟩
  by_cases hthird : E a b c ≤ 3*b
  · exact h.third a b c hs hthird
  have hg : L a b+5 ≤ c := by omega
  have he : 3*b < E a b c := by omega
  by_cases h4 : a=4
  · exact h.four a b c hs h4
  by_cases h5 : a=5
  · exact h.five a b c hs h5
  by_cases h6 : a=6
  · exact h.six a b c hs h6
  by_cases h8 : a ≤ 8
  · exact h.sevenEight a b c hs ⟨by omega,h8⟩
  by_cases h10 : a ≤ 10
  · exact h.nineTen a b c hs ⟨by omega,h10⟩
  by_cases h11 : a=11
  · exact h.eleven a b c hs h11
  by_cases h12 : a=12
  · exact h.twelve a b c hs h12
  by_cases h24 : a ≤ 24
  · have h13 : 13 ≤ a := by omega
    by_cases h65 : 65 ≤ b
    · exact h.seamWide a b c hs ⟨h13,h24,h65⟩
    have h64 : b ≤ 64 := by omega
    by_cases hlower : c ≤ 2*L a b-6
    · exact h.smallLower a b c hs ⟨h13,h24,h64,hg,hlower,he⟩
    have hupper : 2*L a b-5 ≤ c := by omega
    by_cases h35 : 35 ≤ b
    · exact h.smallUpper35 a b c hs ⟨h13,h24,h35,h64,hg,hupper,he⟩
    · exact h.smallUpper34 a b c hs ⟨h13,h24,by omega,hg,hupper,he⟩
  by_cases h48 : 48 ≤ a
  · exact h.fortyEight a b c hs h48
  have h25 : 25 ≤ a := by omega
  have h47 : a ≤ 47 := by omega
  by_cases h400 : 400*a ≤ b
  · exact h.middleOuter a b c hs ⟨h25,h47,h400⟩
  have h400' : b < 400*a := by omega
  by_cases h4a : 4*a ≤ b
  · by_cases hb : c-L a b ≤ b
    · exact h.middleBraid a b c hs ⟨h25,h47,h4a,h400',hg,hb,he⟩
    · exact h.middleProjective a b c hs ⟨h25,h47,h4a,h400',hg,by omega,he⟩
  · by_cases hc' : c ≤ 2*L a b-6
    · exact h.middleCentered a b c hs ⟨h25,h47,by omega,hg,hc',he⟩
    · exact h.middleUpper47 a b c hs ⟨h25,h47,by omega,hg,by omega,he⟩

/-- Once the named paper inputs are actually proved, this theorem
closes the strict target without further finite checking. -/
theorem exact_from_paper (h : PaperInputs) : H3Exact :=
  exact_iff_complex.mpr (complex_from_paper h)

theorem inclusive_from_paper (h : PaperInputs) (hb : UpperBoundaryComplex) :
    H3Inclusive :=
  inclusive_of_strict_and_boundary (exact_from_paper h) hb

#print axioms complex_from_paper
#print axioms exact_from_paper
#print axioms inclusive_from_paper

end ResearchVerification.Friedland.RectH3.PaperAssembly
