import FABScope

namespace RectangularH3.HalfBox
open RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd RectangularH3.Reduction980
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

def A : Scope := box1160 done1275 (box1160 done1161 pendingFA)
def B : Scope := box1160 done1275 (box1160 done1161 pendingFB)
def Half (a b r:ℕ) := a∣2*r ∨ b∣2*r
def other (S:Scope) : Scope := fun a b r => S a b r ∧ ¬ Half a b r
variable {a b r:ℕ}

theorem range_of_widths (h : widths1118 a b r) (le : a≤b) : Certificate987.range a b := by
  unfold Certificate987.range
  rcases h with h|h <;> omega

theorem rate_min (ha:25≤a) : 195≤Certificate987.rate a b := by
  unfold Certificate987.rate
  dsimp only
  rw [if_neg (by omega : ¬ a≤24)]
  split_ifs <;> omega

theorem B_width (p:B a b r) : 25≤a := by
  have c : Charge101.unmetBox Unified93.fb a b r := p.1.1.1.1.1.1
  have y : Checked60.B a b r := c.1.1.1.1.1
  have z : Checked52.B a b r := y.1.1
  have d : Checked47.B a b r := z.1.1.1.1.1.1.1.1
  exact d.1.1.1

theorem B_rate (p:B a b r) (ab:a≤b) : a*b*195<1000*(a*b-r) := by
  have h : beyond (Charge101.unmetBox Unified93.fb) a b r := p.1.1.1
  have bound := h.2 (range_of_widths (widthB1118 h) ab) (.inl (B_width p))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (rate_min (b:=b) (B_width p))) bound

theorem B_grid (p:B a b r) (w:literalFiniteWindow0031 a b r) (q:Q193 a b r) (d:Half a b r) :
    GridSpan a b (smallRankHigh0225 a b r) r := by
  have h := B_rate p w.2.1
  have lim := Nat.mul_le_mul_right b (B_width p)
  exact grid w (of_deficit w q d (by omega))

theorem FBHalf : Box193 (fun a b r => B a b r ∧ Half a b r) := by
  intro a b r h w q _ _ _ _
  exact B_grid h.1 w q h.2

theorem FB_residual (S : Scope) (sub : ∀ {a b r}, S a b r → B a b r) :
    Box193 S ↔ Box193 (other S) := by
  refine ⟨fun g a b r h => g a b r h.1,?_⟩
  intro g a b r h w q d t u v
  by_cases z : Half a b r
  · exact B_grid (sub h) w q z
  exact g a b r ⟨h,z⟩ w q d t u v

theorem finite1275_iff : finite1275 ↔ Box193 (left A) ∧ Box193 (other B) :=
  and_congr (trim A) (FB_residual B (fun h=>h))

#print axioms B_width
#print axioms B_rate
#print axioms B_grid
#print axioms FBHalf
#print axioms FB_residual
#print axioms finite1275_iff
end RectangularH3.HalfBox
