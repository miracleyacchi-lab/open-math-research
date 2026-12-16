import WideLowRows35
import WideHalfThird35

/-! Width-free small first axes. A short strip is either a middle slice
or one of four explicitly realized tensors. -/
namespace RectangularH3.Wide29.Low35
open Split26 Packet.Multi.Spare
variable {a b c q p w : ℕ}

theorem seven : GridSpan 7 14 60 75 := by
  have arm : NatRealized 7 4 10 0 0 58 5 :=
    Poles.arm_band (D:=23) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have h : Block 7 14 4 5 75 1 :=
    realized_nat_split 7 4 4 10 5 0 0 0 12 58 0 (route_sound small_realized tiny3) arm
  have g := block_repeat h 15 (by decide)
  apply Boundary.Matching.swap_last
  exact grid_of_realized g

theorem saved_grid (H : Strict a b c) (s : Saved a b c) :
    GridSpan a b c (expected a b c) := by
  rcases s with h | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact integral_middle H h
  · exact grid_of_realized (route_sound small_realized tiny0)
  · exact grid_of_realized (route_sound small_realized tiny1)
  · exact grid_of_realized (route_sound small_realized tiny2)
  · exact seven

theorem strip_grid (H : Strict a b c) (he : q*expected a b c=p*c)
    (hw : b<w) (hs : strips q a p w=true) : GridSpan a b c (expected a b c) := by
  have t := List.all_eq_true.mp hs b (List.mem_range.mpr hw)
  rw [if_pos H.ordered₁] at t
  have j := List.all_eq_true.mp t c (List.mem_range.mpr H.upper)
  exact saved_grid H (of_decide_eq_true j H.ordered₂ he)

theorem low_grid (H : Strict a b c) (hq : q=3 ∨ q=4)
    (hp : q<p) (hl : 2*p<q*a) (hd : q∣c) (he : q*expected a b c=p*c)
    (row : Entry q a p) : GridSpan a b c (expected a b c) := by
  obtain ⟨i,w,y,h,g⟩ := row
  obtain ⟨hi,hr,ht,hw,hp',hf,hs,hstrip⟩ := h
  by_cases hb : w≤b
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, a=i+q*k := by
      refine ⟨(a-i)/q,?_⟩
      rcases hq with rfl|rfl <;> omega
    let D := w*q-p
    have hd' : D+p=w*q := by unfold D;rw [Nat.mul_comm w q];omega
    have hD : q≤D := by unfold D;rw [Nat.mul_comm w q];omega
    have G := raise_height (by omega) hw hp.le hd' hD (route_sound small_realized g) k
    have J := lifted_cost hi hf hd' hs k
    rw [←hk] at G J
    have ha := H.first
    exact transposed_anchor H (by omega) (by omega) hp.le (by omega) hb J G hd he
  exact strip_grid H he (by omega) hstrip

#print axioms seven
#print axioms saved_grid
#print axioms strip_grid
#print axioms low_grid
end RectangularH3.Wide29.Low35
