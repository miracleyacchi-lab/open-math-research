import ThirdG9StepBLiteralBins0857

namespace RectangularH3.ThirdG9

noncomputable section

/-- Exact same-mask owner bank. The row pair is fixed; radial columns
must be selected even for marks owned outside it. -/
def g9OddPairSelect1328 {a b c r : ℕ} {S B : Type*}
    (recv : Fin c → B) (own : Fin r → Fin c) (star : Fin r → Option B)
    (l : S → Fin r) (b0 : B) :
    G9LiteralBinColumns0857 (a:=a) (b:=b) recv own star l b0 →
      G9Col0412 a b c r S := Subtype.val

theorem g9_odd_pair_select_arms1328 {a b c r : ℕ} {S B : Type*}
    (recv : Fin c → B) (own : Fin r → Fin c) (star : Fin r → Option B)
    (l : S → Fin r) (b0 : B) (i : Fin r) (hi : recv (own i)=b0) :
    (∀ j : Fin a, ∃ q, g9OddPairSelect1328 (a:=a) (b:=b) recv own star l b0 q=.inl (i,.inl j)) ∧
    (∀ j : Fin b, ∃ q, g9OddPairSelect1328 (a:=a) (b:=b) recv own star l b0 q=.inl (i,.inr (.inl j))) := by
  constructor <;> intro j
  · exact ⟨⟨.inl (i,.inl j), congrArg some hi⟩,rfl⟩
  · exact ⟨⟨.inl (i,.inr (.inl j)), congrArg some hi⟩,rfl⟩

end
end RectangularH3.ThirdG9
