import U4OriginalNarrowActualFourBankDec27
open RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd
open RectangularH3.EarlyTransport46 RectangularH3.PaperPencil RectangularH3.Packet
namespace RectangularH3.V24Central
set_option maxHeartbeats 1200000
variable {a b c : ℕ}

/-- Widen §7.38 to a lower band in the literal B and C boxes. -/
def lowNarrow (a b c : ℕ) : Prop :=
  3*a≤b ∧ 120≤b ∧ (4*a+2≤b ∨ L a b+6≤c) ∧ (220≤b ∨ c≤L a b+13) ∧ c≤L a b+27

theorem lowNarrowGrid (ha : 25≤a) (lo : L a b+5≤c) (narrow : lowNarrow a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨w,hb,l,k,cap⟩:=narrow
  by_cases hi : 16*a≤b
  · exact frame738Grid ha hi lo cap
  have bound := And.intro w (And.intro hb (And.intro (Nat.lt_of_not_le hi) (And.intro l k)))
  obtain ⟨F⟩ := frame738N ha bound lo cap
  exact F.gridOfBanks (auth:=F.Auth) (F.bankN ha bound lo cap)
    (F.admissibleAuth (Frame738.mass_boundN ha bound lo cap))

#check @lowNarrowGrid
#print axioms lowNarrowGrid
end RectangularH3.V24Central
namespace RectangularH3.Backwards107.YearEnd
/-- Original narrow-width §7.38 grid is consumed at every actual fourth scope. -/
theorem fourth_at_every_actual_scope_is_exactly_nonpay_for_the_genuine_narrow_frame_dec27 (P:Scope):
 RootPortFourth198 P ↔ RootPortFourth198 (fun a b c=>P a b c ∧ ¬RectangularH3.V24Central.lowNarrow a b c) := by
 constructor
 · intro h a b c s g
   exact h s ⟨g.1.1,g.2⟩
 · intro h a b c s g lo hi ha no hard
   classical
   by_cases paid:RectangularH3.V24Central.lowNarrow a b c
   · exact RectangularH3.V24Central.lowNarrowGrid (by omega) lo paid
   · exact h s ⟨⟨g.1,paid⟩,g.2⟩ lo hi ha no hard
#check @fourth_at_every_actual_scope_is_exactly_nonpay_for_the_genuine_narrow_frame_dec27
#print axioms fourth_at_every_actual_scope_is_exactly_nonpay_for_the_genuine_narrow_frame_dec27
end RectangularH3.Backwards107.YearEnd
