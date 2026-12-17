import ThirdCriticalDeficit101

namespace RectangularH3.EarlyTransport46

/-- The sixty exact integer parameter pairs in the t=4 positive
canonical third-gap shortage branch. -/
def FourCanonicalCases106 (a b : Nat) : Prop :=
  (a=9 ∧ 44≤b ∧ b≤66) ∨
  (a=10 ∧ 26≤b ∧ b≤37) ∨
  (a=11 ∧ 20≤b ∧ b≤27) ∨
  (a=12 ∧ 17≤b ∧ b≤22) ∨
  (a=13 ∧ 15≤b ∧ b≤19) ∨
  (a=14 ∧ 14≤b ∧ b≤17) ∨
  (a=15 ∧ 15≤b ∧ b≤16)

def FourCanonicalThin106 (a b : Nat) : Prop :=
  a≤b ∧ 4*(a+b-2-4+1)≤a*b-thirdCritical101 a b ∧
  a*b-thirdCritical101 a b≤4*(a+b-2) ∧
  thirdCritical101 a b<(a+b+1)*4

private theorem canon_four_9_row106 :
    ∀ b : Fin 67, FourCanonicalThin106 9 b.val ↔ FourCanonicalCases106 9 b.val := by
  unfold FourCanonicalThin106 FourCanonicalCases106
  decide

private theorem canon_four_10_row106 :
    ∀ b : Fin 67, FourCanonicalThin106 10 b.val ↔ FourCanonicalCases106 10 b.val := by
  unfold FourCanonicalThin106 FourCanonicalCases106
  decide

private theorem canon_four_11_row106 :
    ∀ b : Fin 67, FourCanonicalThin106 11 b.val ↔ FourCanonicalCases106 11 b.val := by
  unfold FourCanonicalThin106 FourCanonicalCases106
  decide

private theorem canon_four_12_row106 :
    ∀ b : Fin 67, FourCanonicalThin106 12 b.val ↔ FourCanonicalCases106 12 b.val := by
  unfold FourCanonicalThin106 FourCanonicalCases106
  decide

private theorem canon_four_13_row106 :
    ∀ b : Fin 67, FourCanonicalThin106 13 b.val ↔ FourCanonicalCases106 13 b.val := by
  unfold FourCanonicalThin106 FourCanonicalCases106
  decide

private theorem canon_four_14_row106 :
    ∀ b : Fin 67, FourCanonicalThin106 14 b.val ↔ FourCanonicalCases106 14 b.val := by
  unfold FourCanonicalThin106 FourCanonicalCases106
  decide

private theorem canon_four_15_row106 :
    ∀ b : Fin 67, FourCanonicalThin106 15 b.val ↔ FourCanonicalCases106 15 b.val := by
  unfold FourCanonicalThin106 FourCanonicalCases106
  decide

theorem four_canonical_bounded_iff106 {a b : Nat} (ha : 9≤a) (ha' : a<16) (hb : b<67) :
    FourCanonicalThin106 a b ↔ FourCanonicalCases106 a b := by
  have h : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact canon_four_9_row106 ⟨b,hb⟩
  · exact canon_four_10_row106 ⟨b,hb⟩
  · exact canon_four_11_row106 ⟨b,hb⟩
  · exact canon_four_12_row106 ⟨b,hb⟩
  · exact canon_four_13_row106 ⟨b,hb⟩
  · exact canon_four_14_row106 ⟨b,hb⟩
  · exact canon_four_15_row106 ⟨b,hb⟩

#print axioms four_canonical_bounded_iff106
end RectangularH3.EarlyTransport46
