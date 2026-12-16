import UpperPacketTest
import MidRotorGate
import PlateauEndpoint

/-!
An explicit two-donor plan is needed only at the greatest remaining width
of a constant-rank interval. The interval admission test uses a single strict
cross-product inequality; no monotonicity assumption about contact charge.
-/
namespace RectangularH3.Packet.Upper
variable {a b c C z : ℕ}

def InInterval (rows : List ℕ) (a b c : ℕ) : Prop :=
  ∃ z∈rows, a=z%32 ∧ b=z/32%128 ∧
    let top := z/4096%512
    let r := expected a b top
    c≤top ∧ top<RectangularH3.Upper a b ∧ (r-1)*L a b < (a*b-r+1)*c

theorem project_rotor (hs : Strict a b c) (hle : c ≤ C)
    (hcap : C < RectangularH3.Upper a b)
    (hlo : (expected a b C-1)*L a b < (a*b-expected a b C+1)*c)
    (hp : Rotor.probe a b C z=true) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have ht : Strict a b C := ⟨ha,hb,hc.trans_le hle,hcap⟩
  obtain ⟨hr,hm⟩ := expected_pos_lt_product ht
  have htop := ((critical_plateau (by omega : 2≤a+b) hr hm.le
    (by omega : 0<L a b+C)).mp rfl).2
  have eq : expected a b c = expected a b C :=
    (critical_plateau (by omega) hr hm.le (by omega)).mpr
      ⟨hlo,(Nat.mul_le_mul_left _ hle).trans htop⟩
  exact grid_on_smaller_critical_plateau hle eq
    (complex_of_grid (Rotor.grid_probe ha (ha.trans hb) (by omega) hp))

theorem grid_interval {rows : List ℕ} (hs : Strict a b c)
    (passed : rows.all checked = true) (h : InInterval rows a b c) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨code,hcode,rfl,rfl,h₀⟩ := h
  exact project_rotor (z:=code/2097152) hs h₀.1 h₀.2.1 h₀.2.2
    (List.all_eq_true.mp passed code hcode)

#print axioms project_rotor
#print axioms grid_interval
end RectangularH3.Packet.Upper
