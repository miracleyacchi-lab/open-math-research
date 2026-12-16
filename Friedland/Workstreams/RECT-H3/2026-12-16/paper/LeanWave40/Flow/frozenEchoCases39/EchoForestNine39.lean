import EchoForestRedeem39
import EchoForestTerminal39
import EchoForestPrime39
import EchoForestA9J3Q5539
import EchoForestA9J3Q5639

/-! Two 44-variable entrances, one unbounded orbit supplier. No
arithmetic restriction on the parity or prime factors of q. -/
namespace RectangularH3.Wide29.Forest39
open Raster

theorem nine_chart : ∀ q, 61≤q → Scaled 9 q (3*q+1) 1 (q-7) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  have a : Progression 7 3 55 := A9J3Q55.checked.redeem rfl rfl rfl
  have b : Progression 7 3 56 := A9J3Q56.checked.redeem rfl rfl rfl
  exact every a b

theorem nine_grid {b c : ℕ} (H : Strict 9 b c) (h : deficit 9 b c=3*(b+7)+1)
    (hb : 183≤b) : GridSpan 9 b c (expected 9 b c) :=
  unit_grid (s:=7) (l:=61) (j:=3) H (by decide) (by decide) h (by decide) hb
    (fun q x _ => nine_chart q x)

#print axioms nine_chart
#print axioms nine_grid
end RectangularH3.Wide29.Forest39
