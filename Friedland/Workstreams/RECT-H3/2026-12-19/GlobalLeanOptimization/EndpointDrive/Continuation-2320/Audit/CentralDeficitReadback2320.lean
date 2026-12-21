import CentralFirstGate2320
import Target
import Mathlib.Tactic.Ring

namespace RectangularH3.V21Windows

open scoped Nat

/-- The V21 rectangle uses the complementary floor of the exact official
ceiling. Both inequalities below use the same positive denominator. -/
theorem ceil_complement2320 (n L c : ℕ) (hd : 0<L+c) :
    n-(n*c ⌈/⌉ (L+c))=n*L/(L+c) := by
  let d := L+c
  have hd' : 0<d := hd
  let r := n*c ⌈/⌉ d
  let p := n*L/d
  have hdn : n*d = n*L+n*c := by simp [d,Nat.mul_add]
  have hp : p≤n := by
    have h : n*L≤n*d := by rw [hdn]; omega
    exact (Nat.div_le_div_right h).trans_eq (Nat.mul_div_cancel n hd)
  have hr : r≤n := (ceilDiv_le_iff_le_mul hd).mpr (by rw [Nat.mul_comm d,hdn]; omega)
  have hrd : n*c≤d*r := (ceilDiv_le_iff_le_mul hd).mp (show r≤r from le_rfl)
  have hpd : p*d≤n*L := Nat.div_mul_le_self _ _
  have he₁ : (n-r)*d+r*d=n*d := by rw [← Nat.add_mul, Nat.sub_add_cancel hr]
  have he₂ : (n-p)*d+p*d=n*d := by rw [← Nat.add_mul, Nat.sub_add_cancel hp]
  have hn : n-r≤p := by
    apply (Nat.le_div_iff_mul_le hd').mpr
    rw [Nat.mul_comm d] at hrd
    omega
  have hm : r≤n-p := by
    apply (ceilDiv_le_iff_le_mul hd').mpr
    change n*c≤d*(n-p)
    rw [Nat.mul_comm d]
    omega
  change n-r=p
  omega

theorem centralE_is_actual_deficit2320 {a b t : ℕ} (ha : 4≤a) :
    centralE a b t = RectangularH3.deficit a b (sideL a b+t) := by
  have hdiv : a+b+(sideL a b+t)-2 = sideL a b+(sideL a b+t) := by unfold sideL; omega
  rw [RectangularH3.deficit, RectangularH3.expected, hdiv,
    ceil_complement2320 (a*b) (sideL a b) (sideL a b+t) (by unfold sideL; omega)]
  unfold centralE
  congr 1
  omega

#print axioms centralE_is_actual_deficit2320

end RectangularH3.V21Windows
