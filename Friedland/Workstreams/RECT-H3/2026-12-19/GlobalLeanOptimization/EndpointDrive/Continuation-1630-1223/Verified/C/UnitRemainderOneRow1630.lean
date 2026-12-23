import Target
import AxisGraphCapacity
import DirectAxes

namespace RectangularH3.AxisGraph
open Nodal
variable {a b c d q R : ℕ}
private theorem unit_widths1630 (_ha : 4 ≤ a) (hb : a ≤ b) (hd : 3 ≤ d)
    (hq : 2 ≤ q) (h : d*q ≤ L a b) : q+1 ≤ b ∧ d+1 ≤ b := by
  have hu : 2*q ≤ d*q := Nat.mul_le_mul_right _ (by omega)
  have hv : d*2 ≤ d*q := Nat.mul_le_mul_left _ hq
  unfold L at h
  omega

theorem unit_marked_direct1630 (ha : 4 ≤ a) (hb : a ≤ b) (hd : 3 ≤ d)
    (hR : a*b = R + (L a b+d)) (hq : 2 ≤ q) (h : d*q ≤ L a b)
    {T : Type} [Fintype T] (hT : Fintype.card T ≤ q+1) (mark : T ↪ Fin R) :
    ∃ x : Fin R → Fin a → ℂ, ∃ y : Fin R → Fin b → ℂ, Direct mark x y := by
  obtain ⟨hqb,hdb⟩ := unit_widths1630 ha hb hd hq h
  have hc : (d+1-1)*(q+1) ≤ b+(a-3)+(d+1) := by
    rw [Nat.add_sub_cancel,Nat.mul_add,mul_one]
    unfold L at h
    omega
  obtain ⟨s,p,r,hr,hp⟩ := slot_colour (by omega : 3 ≤ q+1) (by omega : 4 ≤ d+1)
    hc hqb hdb
  obtain ⟨x,y,hxy⟩ := direct_of_slots s p r hp
  let e : Fin R ≃ Label p r := Fintype.equivOfCardEq (by
    rw [label_card p r hr, Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    have he : (a-3)*(b-1) + a + 3*b = a*b+3 := by
      calc
        _ = (a-3)*(b-1) + ((a-3)+3) + 3*((b-1)+1) :=
          congrArg₂ (· + ·) (congrArg ((a-3)*(b-1) + ·) (show a = a-3+3 by omega)) (congrArg (3 * ·) (show b = b-1+1 by omega))
        _ = ((a-3)+3)*((b-1)+1)+3 := by ring
        _ = _ := by rw [Nat.sub_add_cancel (show 3 ≤ a by omega),
          Nat.sub_add_cancel (show 1 ≤ b by omega)]
    unfold L at hR
    omega)
  let f : Fin a ≃ Row (Fin (a-3)) := Fintype.equivOfCardEq (by
    simp only [Row,Fintype.card_option,Fintype.card_fin]
    omega)
  exact direct_transport (s:=labelMarks s p r)
    (Packing.direct_relabel f (Equiv.refl _) hxy) e mark (by simpa using hT)

theorem unit_budget1630 (hs : Strict a b c) (hd : 0 < d) (hE : deficit a b c = L a b+d) :
    c ≤ expected a b c ∧ (L a b+d)*c ≤ expected a b c * L a b := by
  have ha := hs.first
  have hN : a*b = expected a b c + (L a b+d) := by unfold deficit at hE; omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hp : a*b*c ≤ (L a b+c)*expected a b c := by
    apply (_root_.ceilDiv_le_iff_le_mul (show 0 < L a b+c by unfold L; omega)).mp
    rw [← hden]
    exact le_rfl
  rw [hN, Nat.add_mul (expected a b c), Nat.add_mul (L a b) c, Nat.mul_comm c,
    Nat.mul_comm (L a b) (expected a b c)] at hp
  have hb : (L a b+d)*c ≤ expected a b c * L a b := by omega
  refine ⟨?_,hb⟩
  by_contra! h
  have hh := Nat.mul_le_mul_right (L a b) h.le
  rw [Nat.add_mul, Nat.mul_comm (L a b) c] at hb
  have hd' := Nat.mul_pos hd (show 0<c by have := hs.ordered₂; omega)
  omega

#print axioms unit_marked_direct1630
#print axioms unit_budget1630
end RectangularH3.AxisGraph
