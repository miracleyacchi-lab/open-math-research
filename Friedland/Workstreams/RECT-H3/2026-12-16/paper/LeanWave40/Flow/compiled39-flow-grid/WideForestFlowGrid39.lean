import WideForestFlow39
import WideForestMany39

/-! Unconditional density-two gates. Both entrance parities are
certified independently. The progression, common assignment and grid
lifting hypotheses are discharged, not input arguments. -/
namespace RectangularH3.Wide29.Forest39.Flow
variable {s a b c δ : ℕ}

theorem bound (hs : 4≤s) : (2*s+2)*33≤2*(2*(s+2)*s*s) := by
  have h := Nat.mul_le_mul (show 24≤4*(s+2) by omega) hs
  have t := Nat.mul_le_mul_right s h
  have e : 4*(s+2)*s*s=2*(2*(s+2)*s*s) := by ring
  omega

theorem family (H : Strict (s+2) b c) (lo : 4≤s) (hi : s≤10)
    (he : deficit (s+2) b c=2*(b+s)+δ)
    (hd : 1≤δ) (hu : δ≤2*s) (hb : 2*(2*(s+2)*s*s)≤b) :
    GridSpan (s+2) b c (expected (s+2) b c) :=
  Many.all_layers H le_rfl (by omega) he hd hu (by decide : 2≤33) ((bound lo).trans hb)
    (by decide : 1≤2) (by decide) hb (through12 lo hi) (through12 lo hi)

theorem band (H : Strict a b c) (lo : 6≤a) (hi : a≤12)
    (he : deficit a b c=2*(a+b-2)+δ) (hd : 1≤δ) (hu : δ≤2*(a-2))
    (hb : 4*a*(a-2)*(a-2)≤b) : GridSpan a b c (expected a b c) := by
  let s := a-2
  have ha : s+2=a := by unfold s;omega
  have w : 2*(2*(s+2)*s*s)≤b := by rw [ha,show 2*(2*a*s*s)=4*a*s*s by ring];exact hb
  have e : deficit (s+2) b c=2*(b+s)+δ := by rw [ha,he];omega
  rw [←ha] at H ⊢
  exact family H (by omega) (by omega) e hd hu w

theorem unit (H : Strict a b c) (lo : 6≤a) (hi : a≤12)
    (he : deficit a b c=2*(a+b-2)+1) (hb : 99≤b) :
    GridSpan a b c (expected a b c) := by
  let s := a-2
  have ha : s+2=a := by unfold s;omega
  have e : deficit (s+2) b c=2*(b+s)+1 := by rw [ha,he];omega
  rw [←ha] at H ⊢
  exact unit_grid (s:=s) H le_rfl (by omega) e (show 2≤33 by decide) hb
    (fun q h _ => through12 (by omega) (by omega) q h)

#print axioms bound
#print axioms family
#print axioms band
#print axioms unit
end RectangularH3.Wide29.Forest39.Flow
