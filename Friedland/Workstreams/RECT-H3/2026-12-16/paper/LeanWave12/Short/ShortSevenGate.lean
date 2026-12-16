import ShortSevenLift

namespace RectangularH3.G59
open ShortPlateau

abbrev SevenMatchingRoute : Prop :=
  ∀ b c r : ℕ, 6≤b → 2≤c → c*3≤r → (7-3)*(b-3)-3*3≤r-2*3 → GridSpan 7 b c r

theorem short_seven_of_matching_and_five
    (match3 : SevenMatchingRoute)
    (s11_12 : GridSpan 7 11 12 33) (s11_14 : GridSpan 7 11 14 36)
    (s12_14 : GridSpan 7 12 14 38)
    (s39_40 : GridSpan 7 39 40 130) (s70_72 : GridSpan 7 70 72 240)
    {b c : ℕ} (h : Strict 7 b c) (hc : c≤L 7 b) : GridSpan 7 b c (expected 7 b c) := by
  apply short_seven_of_list _ h hc
  intro b u hlist
  simp only [seedSevenList,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hlist
  rcases hlist with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact s11_12
  · exact s11_14
  · exact s12_14
  · exact match3 18 19 57 (by decide) (by decide) (by decide) (by decide)
  · exact match3 21 23 69 (by decide) (by decide) (by decide) (by decide)
  · exact match3 24 27 81 (by decide) (by decide) (by decide) (by decide)
  · exact match3 27 31 93 (by decide) (by decide) (by decide) (by decide)
  · exact s39_40
  · exact s70_72

#print axioms short_seven_of_matching_and_five
end RectangularH3.G59
