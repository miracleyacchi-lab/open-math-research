import ThirdCriticalDeficit101
namespace RectangularH3.EarlyTransport46
def FifthCases106 (a b : Nat) : Prop :=
  (a=11 ∧ 65≤b ∧ b≤103) ∨
  (a=12 ∧ 37≤b ∧ b≤56) ∨
  (a=13 ∧ 28≤b ∧ b≤41) ∨
  (a=14 ∧ 24≤b ∧ b≤33) ∨
  (a=15 ∧ 21≤b ∧ b≤28) ∨
  (a=16 ∧ 19≤b ∧ b≤25) ∨
  (a=17 ∧ 18≤b ∧ b≤23) ∨
  (a=18 ∧ 18≤b ∧ b≤21) ∨
  (a=19 ∧ 19≤b ∧ b≤20)
def FifthThin106 (a b : Nat) : Prop :=
  a≤b ∧ 5*(a+b-2-5+1)≤a*b-thirdCritical101 a b ∧
  a*b-thirdCritical101 a b≤5*(a+b-2) ∧ thirdCritical101 a b<(a+b+1)*5
private theorem row11 : ∀ b : Fin 104, FifthThin106 11 b.val ↔ FifthCases106 11 b.val := by
  unfold FifthThin106 FifthCases106
  decide
private theorem row12 : ∀ b : Fin 104, FifthThin106 12 b.val ↔ FifthCases106 12 b.val := by
  unfold FifthThin106 FifthCases106
  decide
private theorem row13 : ∀ b : Fin 104, FifthThin106 13 b.val ↔ FifthCases106 13 b.val := by
  unfold FifthThin106 FifthCases106
  decide
private theorem row14 : ∀ b : Fin 104, FifthThin106 14 b.val ↔ FifthCases106 14 b.val := by
  unfold FifthThin106 FifthCases106
  decide
private theorem row15 : ∀ b : Fin 104, FifthThin106 15 b.val ↔ FifthCases106 15 b.val := by
  unfold FifthThin106 FifthCases106
  decide
private theorem row16 : ∀ b : Fin 104, FifthThin106 16 b.val ↔ FifthCases106 16 b.val := by
  unfold FifthThin106 FifthCases106
  decide
private theorem row17 : ∀ b : Fin 104, FifthThin106 17 b.val ↔ FifthCases106 17 b.val := by
  unfold FifthThin106 FifthCases106
  decide
private theorem row18 : ∀ b : Fin 104, FifthThin106 18 b.val ↔ FifthCases106 18 b.val := by
  unfold FifthThin106 FifthCases106
  decide
private theorem row19 : ∀ b : Fin 104, FifthThin106 19 b.val ↔ FifthCases106 19 b.val := by
  unfold FifthThin106 FifthCases106
  decide
theorem fifth_bounded_cases106 {a b : Nat} (ha : 11≤a) (hb : a≤19) (hw : b<104) :
    FifthThin106 a b ↔ FifthCases106 a b := by
  have h : a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 ∨ a=19 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row11 ⟨b,hw⟩
  · exact row12 ⟨b,hw⟩
  · exact row13 ⟨b,hw⟩
  · exact row14 ⟨b,hw⟩
  · exact row15 ⟨b,hw⟩
  · exact row16 ⟨b,hw⟩
  · exact row17 ⟨b,hw⟩
  · exact row18 ⟨b,hw⟩
  · exact row19 ⟨b,hw⟩
#print axioms fifth_bounded_cases106
end RectangularH3.EarlyTransport46
