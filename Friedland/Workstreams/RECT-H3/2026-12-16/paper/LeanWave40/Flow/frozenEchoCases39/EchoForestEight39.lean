import EchoForestRedeem39
import EchoForestTerminal39
import EchoForestPrime39
import EchoForestA8J2Q2639
import EchoForestA8J2Q2739

/-! Two 26-variable entrances, one unbounded orbit supplier. No
arithmetic restriction on the parity or prime factors of q. -/
namespace RectangularH3.Wide29.Forest39
open Raster

theorem eight_chart : ∀ q, 30≤q → Scaled 8 q (2*q+1) 1 (q-6) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  have a : Progression 6 2 26 := A8J2Q26.checked.redeem rfl rfl rfl
  have b : Progression 6 2 27 := A8J2Q27.checked.redeem rfl rfl rfl
  exact every a b

theorem eight_grid {b c : ℕ} (H : Strict 8 b c) (h : deficit 8 b c=2*(b+6)+1)
    (hb : 90≤b) : GridSpan 8 b c (expected 8 b c) :=
  unit_grid (s:=6) (l:=30) (j:=2) H (by decide) (by decide) h (by decide) hb
    (fun q x _ => eight_chart q x)

#print axioms eight_chart
#print axioms eight_grid
end RectangularH3.Wide29.Forest39
