import AxisGraphCapacity
import DirectPacking
import DirectAxes

/-!
# Integer Gale packing from the coloured chart

For every strict format with normal dimension d = E−L at least three,
a group of q owners and its donor is independent as soon as q≥2 and
dq≤L.  If c≤(r−c)q this gives actual tangent span at r, without
d|L, parity, aspect or an auxiliary general-position assumption.
-/
namespace RectangularH3.AxisGraph
open Nodal

variable {a b c d q R : ℕ}

theorem widths (_ha : 4 ≤ a) (hb : a ≤ b) (hd : 3 ≤ d)
    (hq : 2 ≤ q) (h : d*q ≤ L a b) : q+1 ≤ b ∧ d+1 ≤ b := by
  have hu : 2*q ≤ d*q := Nat.mul_le_mul_right _ (by omega)
  have hv : d*2 ≤ d*q := Nat.mul_le_mul_left _ hq
  unfold L at h
  omega

theorem marked_direct (ha : 4 ≤ a) (hb : a ≤ b) (hd : 3 ≤ d)
    (hR : a*b = R + (L a b+d)) (hq : 2 ≤ q) (h : d*q ≤ L a b)
    {T : Type} [Fintype T] (hT : Fintype.card T ≤ q+1) (mark : T ↪ Fin R) :
    ∃ x : Fin R → Fin a → ℂ, ∃ y : Fin R → Fin b → ℂ, Direct mark x y := by
  obtain ⟨hqb,hdb⟩ := widths ha hb hd hq h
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

theorem span (ha : 4 ≤ a) (hb : a ≤ b) (hd : 3 ≤ d)
    (hR : a*b = R + (L a b+d)) (hq : 2 ≤ q) (h : d*q ≤ L a b)
    (hc : c ≤ R) (hcost : c ≤ (R-c)*q) :
    ComplexSpan a b c R := by
  apply Packing.span_of_direct (Nat.add_sub_of_le hc) hcost
  intro T _ hT mark
  exact marked_direct ha hb hd hR hq h hT mark

theorem strict_span (hs : Strict a b c) (hd : 3 ≤ d)
    (hE : deficit a b c = L a b + d) (hq : 2 ≤ q)
    (h : d*q ≤ L a b) (hcost : c ≤ (expected a b c-c)*q) : SpanAt a b c := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  have hr : c ≤ expected a b c := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le,zero_mul] at hcost
    omega
  unfold deficit at hE
  exact span ha hb hd (by omega) hq h hr hcost

theorem strict_grid (hs : Strict a b c) (hd : 3 ≤ d)
    (hE : deficit a b c = L a b + d) (hq : 2 ≤ q)
    (h : d*q ≤ L a b) (hcost : c ≤ (expected a b c-c)*q) :
    GridSpan a b c (expected a b c) :=
  grid_of_complex (strict_span hs hd hE hq h hcost)

#print axioms marked_direct
#print axioms span
#print axioms strict_grid
end RectangularH3.AxisGraph
