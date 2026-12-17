import ThirdCriticalDeficit101
namespace RectangularH3.EarlyTransport46
def TwoCanonicalCases105 (a b : Nat) : Prop :=
  (a=5 ∧ (b=14 ∨ b=15 ∨ b=16)) ∨ (a=6 ∧ (b=9 ∨ b=10)) ∨ (a=7 ∧ b=8)
def ThreeCanonicalCases105 (a b : Nat) : Prop :=
  (a=7 ∧ 27≤b ∧ b≤37) ∨ (a=8 ∧ 17≤b ∧ b≤21) ∨
  (a=9 ∧ 13≤b ∧ b≤16) ∨ (a=10 ∧ (b=12 ∨ b=13)) ∨ (a=11 ∧ (b=11 ∨ b=12))
private theorem canon_2_5_row105 :
    ∀ b : Fin 18, 5≤b.val →
      2*(5+b.val-2-2+1)≤5*b.val-thirdCritical101 5 b.val →
      5*b.val-thirdCritical101 5 b.val≤2*(5+b.val-2) →
      (5+b.val+1)*2>thirdCritical101 5 b.val →
      TwoCanonicalCases105 5 b.val := by
  unfold TwoCanonicalCases105
  decide

private theorem canon_2_6_row105 :
    ∀ b : Fin 18, 6≤b.val →
      2*(6+b.val-2-2+1)≤6*b.val-thirdCritical101 6 b.val →
      6*b.val-thirdCritical101 6 b.val≤2*(6+b.val-2) →
      (6+b.val+1)*2>thirdCritical101 6 b.val →
      TwoCanonicalCases105 6 b.val := by
  unfold TwoCanonicalCases105
  decide

private theorem canon_2_7_row105 :
    ∀ b : Fin 18, 7≤b.val →
      2*(7+b.val-2-2+1)≤7*b.val-thirdCritical101 7 b.val →
      7*b.val-thirdCritical101 7 b.val≤2*(7+b.val-2) →
      (7+b.val+1)*2>thirdCritical101 7 b.val →
      TwoCanonicalCases105 7 b.val := by
  unfold TwoCanonicalCases105
  decide

theorem two_canonical_bounded105 {a b : Nat}
    (ha : 5≤a) (ha' : a<8) (hb : b<18) (hab : a≤b)
    (hlo : 2*(a+b-2-2+1)≤a*b-thirdCritical101 a b)
    (hpos : a*b-thirdCritical101 a b≤2*(a+b-2))
    (hneg : (a+b+1)*2>thirdCritical101 a b) : TwoCanonicalCases105 a b := by
  have h : a=5 ∨ a=6 ∨ a=7 := by omega
  rcases h with rfl|rfl|rfl
  · exact canon_2_5_row105 ⟨b,hb⟩ hab hlo hpos hneg
  · exact canon_2_6_row105 ⟨b,hb⟩ hab hlo hpos hneg
  · exact canon_2_7_row105 ⟨b,hb⟩ hab hlo hpos hneg

private theorem canon_3_7_row105 :
    ∀ b : Fin 39, 7≤b.val →
      3*(7+b.val-2-3+1)≤7*b.val-thirdCritical101 7 b.val →
      7*b.val-thirdCritical101 7 b.val≤3*(7+b.val-2) →
      (7+b.val+1)*3>thirdCritical101 7 b.val →
      ThreeCanonicalCases105 7 b.val := by
  unfold ThreeCanonicalCases105
  decide

private theorem canon_3_8_row105 :
    ∀ b : Fin 39, 8≤b.val →
      3*(8+b.val-2-3+1)≤8*b.val-thirdCritical101 8 b.val →
      8*b.val-thirdCritical101 8 b.val≤3*(8+b.val-2) →
      (8+b.val+1)*3>thirdCritical101 8 b.val →
      ThreeCanonicalCases105 8 b.val := by
  unfold ThreeCanonicalCases105
  decide

private theorem canon_3_9_row105 :
    ∀ b : Fin 39, 9≤b.val →
      3*(9+b.val-2-3+1)≤9*b.val-thirdCritical101 9 b.val →
      9*b.val-thirdCritical101 9 b.val≤3*(9+b.val-2) →
      (9+b.val+1)*3>thirdCritical101 9 b.val →
      ThreeCanonicalCases105 9 b.val := by
  unfold ThreeCanonicalCases105
  decide

private theorem canon_3_10_row105 :
    ∀ b : Fin 39, 10≤b.val →
      3*(10+b.val-2-3+1)≤10*b.val-thirdCritical101 10 b.val →
      10*b.val-thirdCritical101 10 b.val≤3*(10+b.val-2) →
      (10+b.val+1)*3>thirdCritical101 10 b.val →
      ThreeCanonicalCases105 10 b.val := by
  unfold ThreeCanonicalCases105
  decide

private theorem canon_3_11_row105 :
    ∀ b : Fin 39, 11≤b.val →
      3*(11+b.val-2-3+1)≤11*b.val-thirdCritical101 11 b.val →
      11*b.val-thirdCritical101 11 b.val≤3*(11+b.val-2) →
      (11+b.val+1)*3>thirdCritical101 11 b.val →
      ThreeCanonicalCases105 11 b.val := by
  unfold ThreeCanonicalCases105
  decide

theorem three_canonical_bounded105 {a b : Nat}
    (ha : 7≤a) (ha' : a<12) (hb : b<39) (hab : a≤b)
    (hlo : 3*(a+b-2-3+1)≤a*b-thirdCritical101 a b)
    (hpos : a*b-thirdCritical101 a b≤3*(a+b-2))
    (hneg : (a+b+1)*3>thirdCritical101 a b) : ThreeCanonicalCases105 a b := by
  have h : a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact canon_3_7_row105 ⟨b,hb⟩ hab hlo hpos hneg
  · exact canon_3_8_row105 ⟨b,hb⟩ hab hlo hpos hneg
  · exact canon_3_9_row105 ⟨b,hb⟩ hab hlo hpos hneg
  · exact canon_3_10_row105 ⟨b,hb⟩ hab hlo hpos hneg
  · exact canon_3_11_row105 ⟨b,hb⟩ hab hlo hpos hneg

#print axioms two_canonical_bounded105
#print axioms three_canonical_bounded105
end RectangularH3.EarlyTransport46
