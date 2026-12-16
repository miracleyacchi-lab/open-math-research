import WideForestFlowStep39
import EchoForestA25J2Q36Chain39
import EchoForestA25J2Q37Chain39
import EchoForestPrime39
import EchoForestRedeem39

/-! Uniform lower endpoint for critical formats.  The original cubic
polynomial normalization is replaced by two one-step inequalities. -/
namespace RectangularH3.Wide29.Forest39.Invoice
variable {s b c R δ : ℕ}

theorem tilt_start (hs : 23≤s) (hb : s+2≤b) (e : δ*(s+17)≤b+s)
    (hr : R+2*s+δ=s*b)
    (hx : R*(b+s)<(2*(b+s)+δ+1)*c+(b+s)) : 5*(s+17)≤c := by
  have d : δ≤b+s := (Nat.le_mul_of_pos_right δ (by omega : 0<s+17)).trans e
  have r := Nat.mul_le_mul_right b hs
  have y : 2*(5*(s+17))+11≤R := by omega
  have t : (δ+1)*(s+17)≤2*(b+s) := by
    rw [Nat.succ_mul]
    omega
  by_contra! no
  refine (not_le_of_gt hx) ?_
  calc
    _ ≤ (2*(b+s)+δ+1)*(5*(s+17))+(b+s) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ no.le) _
    _ = (2*(5*(s+17))+1)*(b+s)+5*((δ+1)*(s+17)) := by ring
    _ ≤ (2*(5*(s+17))+1)*(b+s)+5*(2*(b+s)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ t) _
    _ = (2*(5*(s+17))+11)*(b+s) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ y

theorem upright (H : Strict (s+2) b c) (hs : 23≤s)
    (he : deficit (s+2) b c=2*(b+s)+1)
    (G : ∀ q, s+17≤q → Scaled (s+2) q (2*q+1) 1 (q-s)) :
    GridSpan (s+2) b c (expected (s+2) b c) := by
  have hb := H.ordered₁
  obtain ⟨hr,_,hx⟩ := Joint38.actual H (by omega) he
  rw [Nat.add_sub_cancel] at hr
  exact Flow.one H le_rfl (by omega) he (by omega)
    (tilt_start hs hb (by omega) hr hx) (by omega) G

#print axioms tilt_start
#print axioms upright
end RectangularH3.Wide29.Forest39.Invoice

/-! All widths on the unit-offset layer, directly from two actual
  finite witnesses; no first-axis insertion is needed in this base case. -/
namespace RectangularH3.Wide29.Forest39.Splice
open Raster

theorem line25 : ∀ q, 40≤q → Scaled 25 q (2*q+1) 1 (q-23) := by
  let _ : Fact (Nat.Prime 65537) := ⟨field_prime⟩
  have x : Progression 23 2 36 := A25J2Q36Chain.checked.redeem rfl rfl rfl
  have y : Progression 23 2 37 := A25J2Q37Chain.checked.redeem rfl rfl rfl
  exact every x y

variable {b c : ℕ}

theorem unit25 (H : Strict 25 b c)
    (he : deficit 25 b c=2*(b+23)+1) :
    GridSpan 25 b c (expected 25 b c) :=
  Invoice.upright (s:=23) H (by decide) he line25

#print axioms line25
#print axioms unit25
end RectangularH3.Wide29.Forest39.Splice
