import AxisGraphThreeColours0941
import AxisGraphRemainder

namespace RectangularH3.AxisGraph
open Nodal

variable {a b c q R : ℕ}

theorem marked_direct_two (ha : 4 ≤ a) (hb : a ≤ b)
    (hR : a*b = R + (L a b+2)) (hq : 4 ≤ q) (h : 2*q ≤ L a b)
    {T : Type} [Fintype T] (hT : Fintype.card T ≤ q+1) (mark : T ↪ Fin R) :
    ∃ x : Fin R → Fin a → ℂ, ∃ y : Fin R → Fin b → ℂ, Direct mark x y := by
  have hqb : q+1 ≤ b := by unfold L at h; omega
  have hdb : 3 ≤ b := by omega
  have hc : (3-1)*(q+1) ≤ b+(a-3)+3 := by
    unfold L at h
    omega
  obtain ⟨s,p,r,hr,hp⟩ := slot_colour_three (by omega : 5 ≤ q+1) hc hqb hdb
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


theorem strict_two_grid (hs : Strict a b c) (ha : 13 ≤ a)
    (hf : deficit a b c = L a b+2)
    (hslack : (expected a b c-c)*(L a b%2) ≤
      expected a b c*L a b-deficit a b c*c) :
    GridSpan a b c (expected a b c) := by
  have hb := hs.ordered₁
  have hd : 0 < (2:ℕ) := by decide
  rw [hf] at hslack
  obtain ⟨hc,hbgt⟩ := budget hs hd hf
  have hh : 2*2 ≤ L a b := by unfold L; omega
  obtain ⟨q, _, hl, hcost⟩ := (integral_iff hd hc hbgt).mpr ⟨hh,hslack⟩
  let q' := L a b/2
  have hqle : q ≤ q' := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  have hq' : 4 ≤ q' := by unfold q' L; omega
  have hL : 2*q' ≤ L a b := Nat.mul_div_le _ _
  have hcost' := hcost.trans (Nat.mul_le_mul_left _ hqle)
  have hR : a*b = expected a b c + (L a b+2) := by unfold deficit at hf; omega
  apply grid_of_complex
  apply Packing.span_of_direct (Nat.add_sub_of_le hc) hcost'
  intro T _ hT mark
  exact marked_direct_two hs.first hb hR hq' hL hT mark

#print axioms marked_direct_two
#print axioms strict_two_grid

end RectangularH3.AxisGraph

namespace RectangularH3.Backwards107

def sharedSpineCase3aTwoIntegerHit0941 (a b c : ℕ) : Prop :=
  13 ≤ a ∧ deficit a b c=L a b+2 ∧ 2*deficit a b c≤3*b ∧
  (expected a b c-c)*(L a b%2) ≤ expected a b c*L a b-deficit a b c*c

theorem case3a_two_integer_grid_0941 {a b c : ℕ}
    (hs : Strict a b c) (h : sharedSpineCase3aTwoIntegerHit0941 a b c) :
    GridSpan a b c (expected a b c) :=
  AxisGraph.strict_two_grid hs h.1 h.2.1 h.2.2.2

theorem case3a_two_13_27_295_0941 : GridSpan 13 27 295 311 := by
  have hs : Strict 13 27 295 := ⟨by decide,by decide,by decide,by decide⟩
  have hh : sharedSpineCase3aTwoIntegerHit0941 13 27 295 := by
    unfold sharedSpineCase3aTwoIntegerHit0941
    decide +kernel
  have hR : expected 13 27 295 = 311 := by decide +kernel
  simpa only [hR] using case3a_two_integer_grid_0941 hs hh

#print axioms case3a_two_integer_grid_0941
#print axioms case3a_two_13_27_295_0941

end RectangularH3.Backwards107
