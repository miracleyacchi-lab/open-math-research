import Early39Fifth
import Early45Realize
import PairGhost39
import PairDualSupply39

namespace RectangularH3.Middle50
open Split26
variable {a b c R : ℕ}

theorem realized_of_grid (h : GridSpan a b c R) :
    NatRealized a b c R 0 0 0 := by
  obtain ⟨x,y,z,hxyz⟩ := complex_of_grid h
  apply Pair39.Ghost.drop_zero (r:=R) (g:=0) x y z (fun t => Fin.elim0 t)
  intro f
  obtain ⟨u,v,w,hw⟩ := hxyz (fun i j k => f (i,j,k))
  let vel : ArmIndex a b c R → ℂ
    | (t,.inl i) => u t i
    | (t,.inr (.inl j)) => v t j
    | (t,.inr (.inr k)) => w t k
  refine ⟨vel,?_⟩
  funext ⟨i,j,k⟩
  rw [tangentMatrix_action]
  exact (hw i j k).symm

#print axioms realized_of_grid
end RectangularH3.Middle50

/-! Complete incidence data for five thin strips. The only literal
checks here are maps of finite sets, not ranks. -/
namespace RectangularH3.AxisGraph.Many.Spatial.Six
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

def three : Layout 6 2 1 2 7 0 where
  seat := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]
  rep := ![0, 1, 2, 3, 4, 5, 6]
  pivot := ![0]
  mark := ![![1, 2, 3], ![4, 5, 6]]
  route := ![![0], ![0], ![0], ![0], ![3], ![3], ![3]]
  tap := Fin.elim0
theorem three_sound : three.Sound 3 := by
  unfold Layout.Sound
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
#print axioms three_sound

def four : Layout 6 3 2 2 9 1 where
  seat := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (1, 1), (2, 1)]
  rep := ![0, 1, 2, 3, 4, 5, 6]
  pivot := ![0, 1]
  mark := ![![8, 4, 6], ![7, 5, 6], ![8, 4, 5]]
  route := ![![0, 0], ![4, 2], ![0, 2], ![0, 2], ![0, 2], ![4, 2], ![0, 0]]
  tap := ![![none, none, none, none, none, none, none, some 0, some 3]]
theorem four_sound : four.Sound 4 := by
  unfold Layout.Sound
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
#print axioms four_sound

def five : Layout 6 6 5 2 11 2 where
  seat := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (0, 1), (3, 1), (4, 1), (1, 1)]
  rep := ![0, 1, 2, 3, 4, 5, 6]
  pivot := ![5, 6, 3, 10, 4]
  mark := ![![7, 1, 2], ![9, 0, 2], ![7, 1, 2], ![9, 0, 1], ![8, 0, 2], ![8, 1, 2]]
  route := ![![0, 0, 0, 0, 0], ![0, 4, 3, 2, 1], ![0, 0, 0, 2, 1], ![0, 4, 3, 2, 1], ![0, 0, 0, 0, 0], ![0, 0, 3, 2, 1], ![5, 4, 3, 2, 1]]
  tap := ![![none, none, none, none, none, none, none, some 3, some 5, some 5, none], ![none, none, none, none, none, none, none, some 4, some 6, some 6, none]]
theorem five_sound : five.Sound 5 := by
  unfold Layout.Sound
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
#print axioms five_sound

def shortFive : Layout 6 5 4 2 10 2 where
  seat := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (0, 1), (3, 1), (4, 1)]
  rep := ![0, 1, 2, 3, 4, 5, 6]
  pivot := ![5, 6, 3, 4]
  mark := ![![7, 1, 2], ![9, 0, 2], ![7, 1, 2], ![8, 1, 2], ![8, 0, 1]]
  route := ![![0, 0, 0, 2], ![0, 4, 3, 2], ![0, 0, 0, 0], ![0, 4, 3, 2], ![0, 0, 0, 0], ![0, 0, 3, 2], ![5, 4, 3, 2]]
  tap := ![![none, none, none, none, none, none, none, some 3, some 5, some 5], ![none, none, none, none, none, none, none, some 4, some 6, some 6]]
theorem shortFive_sound : shortFive.Sound 5 := by
  unfold Layout.Sound
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
#print axioms shortFive_sound

def longFive : Layout 6 6 5 3 12 1 where
  seat := ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (0, 1), (0, 2), (1, 1), (3, 1), (4, 1)]
  rep := ![0, 1, 2, 3, 4, 5, 6]
  pivot := ![0, 1, 2, 10, 11]
  mark := ![![3, 4, 5, 9], ![3, 4, 6, 8], ![3, 5, 6, 7], ![4, 5, 6, 7], ![4, 5, 6, 8], ![3, 5, 6, 9]]
  route := ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 2, 1], ![0, 0, 0, 0, 1], ![0, 0, 3, 2, 1], ![0, 4, 3, 2, 1], ![5, 4, 3, 2, 1]]
  tap := ![![none, none, none, none, none, none, none, some 1, some 2, some 2, none, none]]
theorem longFive_sound : longFive.Sound 5 := by
  unfold Layout.Sound
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
#print axioms longFive_sound
end RectangularH3.AxisGraph.Many.Spatial.Six

/-! Width-free d=6 Gale routes. The thin chart cases are kept separate
from the small-width literal cells. -/
namespace RectangularH3.AxisGraph.Many
variable {a b c : ℕ}

theorem six_wide (H : Strict a b c) (hE : deficit a b c=L a b+6)
    (ha : 5 ≤ a) (hl : 18 ≤ L a b) (hn : L a b≠23) :
    GridSpan a b c (expected a b c) := by
  have hb := H.ordered₁
  have hp : a*b+25=(a-5)*(b-5)+5*(a+b) := by
    conv_lhs => rw [show a=a-5+5 by omega,show b=b-5+5 by omega]
    rw [show a+b=(a-5)+(b-5)+10 by omega]
    ring
  have hfee : toll 6=20 := by decide
  have hw : 2*(L a b+6)+toll 6≤ a*b+1 := by
    unfold L at hl ⊢
    omega
  by_cases h : 24 ≤ L a b
  · exact rainbow_area H hE (by decide) h hw
  have hj : L a b=18 ∨ L a b=19 ∨ L a b=20 ∨ L a b=21 ∨ L a b=22 := by omega
  have hr : a*b=expected a b c+(L a b+6) := by unfold deficit at hE;omega
  rcases hj with h|h|h|h|h
  · exact strict_dvd H (by decide) hE (by omega) ⟨3,h⟩
  · exact Pivot.strict_pivot H hE (by decide) (by decide : 3≤3) h
  · exact exact_power H hE (by decide) (by decide : 2≤2) (by decide) (by decide : 3≤3)
      (by decide) h (by decide : 0<3) (by decide : 0<1) (by decide) (by decide) (by omega)
  · exact exact_power H hE (by decide) (by decide : 2≤3) (by decide) (by decide : 3≤3)
      (by decide) h (by decide : 0<2) (by decide : 0<1) (by decide) (by decide) (by omega)
  · exact painted_grid H hE (by decide : 2≤3) (by decide) (by unfold L at h;omega) h hw
open Split26 Wide29

/-! The L=14 profile has only 13 free palette places, not 14.
Use the exact 4×5×7 seed at 10 owners instead of that layout. -/
theorem exchange_seven {R : ℕ} (ha : 4≤a) (hb : 5≤b)
    (hv : a*b*7≤10*(a+b-2)+7*R) : Wide29.Piece a 7 b R 10 := by
  have hs : Strict 4 5 7 := ⟨by decide,by decide,by decide,by decide⟩
  have h : GridSpan 4 5 7 10 := Four.Jet.four_complete _ _ hs
  exact Pair39.Dual.perfect_piece (by decide) (by decide) ha hb
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Middle50.realized_of_grid h) hv

theorem fourteen (H : Strict a b c) (hE : deficit a b c=L a b+6)
    (ha : 5≤a) (hl : L a b=14) : GridSpan a b c (expected a b c) := by
  have hb := H.ordered₁
  have he : a+b=16 := by unfold L at hl;omega
  have hr : a*b=expected a b c+20 := by unfold deficit at hE;omega
  have h₁ : Wide29.Piece a 7 b (expected a b c) 10 := exchange_seven (by omega) (by omega) (by omega)
  have h₂ : Wide29.Piece a 2 b (expected a b c) 3 := Middle38.SplitPrice.half
    (by decide) (by decide) (by omega) (by omega) (by rw [Nat.mul_assoc 2 a b];omega)
  have hw : 20*c≤expected a b c*14 := by
    have hy := (budget H (by decide : 0<6) hE).2
    rw [hl] at hy
    exact hy
  have mix (u v : ℕ) (h₃ : c≤u*7+v*2) (h₄ : u*10+v*3≤expected a b c) :
      GridSpan a b c (expected a b c) := by
    have G := ((Tickets.repeat_piece h₁ u (by omega)).add
      (Tickets.repeat_piece h₂ v (by omega)) h₄).close h₄
    exact grid_of_complex (span_project_last h₃ (complex_of_grid
      (grid_of_realized (realized_bc G))))
  rcases (show a=5 ∨ a=6 ∨ a=7 ∨ a=8 by omega) with rfl|rfl|rfl|rfl
  · apply mix 2 5 <;> omega
  · apply mix 4 0 <;> omega
  · apply mix 4 1 <;> omega
  · apply mix 4 1 <;> omega

#print axioms exchange_seven
#print axioms fourteen

open Spatial.Six
/-! Six widths induced by actual, not averaged, incidences. -/
set_option maxHeartbeats 800000 in
theorem star_six (H : Strict a b c) (hE : deficit a b c=L a b+6)
    (ha : 5≤a) (hw : 14≤L a b) : GridSpan a b c (expected a b c) := by
  have hb := H.ordered₁
  have hp : a*b+25=(a-5)*(b-5)+5*(a+b) := by
    conv_lhs => rw [show a=a-5+5 by omega,show b=b-5+5 by omega]
    rw [show a+b=(a-5)+(b-5)+10 by omega]
    ring
  have hr : a*b=expected a b c+(L a b+6) := by unfold deficit at hE;omega
  have hl : a+b=L a b+2 := by unfold L;omega
  by_cases h : 18≤L a b ∧ L a b≠23
  · exact six_wide H hE ha h.1 h.2
  rcases (show L a b=14 ∨ L a b=15 ∨ L a b=16 ∨ L a b=17 ∨ L a b=23 by omega) with h|h|h|h|h
  · exact fourteen H hE ha h
  · exact three.grid (s:=3) (by decide) (by decide) three_sound H hE
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide) h
      (by change 27≤expected a b c+1;omega)
      (exact_fit H hE (by decide) (show L a b=6*2+3 from h) (by decide : 0<2) (by decide : 2*3=6*1))
  · exact four.grid (s:=4) (by decide) (by decide) four_sound H hE
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide) h
      (by change 31≤expected a b c+1;omega)
      (exact_fit H hE (by decide) (show L a b=6*2+4 from h) (by decide : 0<3) (by decide : 3*4=6*2))
  · by_cases hn : 11≤b
    · exact five.grid (s:=5) (by decide) (by decide) five_sound H hE
        (by decide) (by decide) (by decide) hn (by omega) (by omega) (by decide) h
        (by change 43≤expected a b c+1;omega)
        (exact_fit H hE (by decide) (show L a b=6*2+5 from h) (by decide : 0<6) rfl)
    have h₁ : a=9 := by omega
    have h₂ : b=10 := by omega
    have h₃ : expected a b c=67 := by
      have : a*b=90 := by rw [h₁,h₂]
      omega
    have h₄ := (budget H (by decide : 0<6) hE).2
    rw [h₃,h] at h₄
    exact shortFive.grid (s:=5) (by decide) (by decide) shortFive_sound H hE
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide) h
      (by change 54≤expected a b c+1;omega) (by dsimp;rw [h₃];omega)
  · exact longFive.grid (s:=5) (by decide) (by decide) longFive_sound H hE
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide) h
      (by change 49≤expected a b c+1;omega)
      (exact_fit H hE (by decide) (show L a b=6*3+5 from h) (by decide : 0<6) (by decide : 6*5=6*5))
open Binary Middle38.SplitPrice

private theorem six_small (H : Strict a b c) (hE : deficit a b c=L a b+6)
    (ha : 5≤a) (hl : L a b<14) : GridSpan a b c (expected a b c) := by
  have hb := H.ordered₁
  have hs : a+b≤15 := by unfold L at hl;omega
  rcases (show a=5 ∨ a=6 ∨ a=7 by omega) with rfl|rfl|rfl
  · rcases (show b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact all_grid_5_5 H
    · exact all_grid_5_6 H
    · exact all_grid_5_7 H
    · exact all_grid_5_8 H
    · exact all_grid_5_9 H
    have hr : expected 5 10 c=31 := by unfold deficit L at hE;omega
    have hc := (budget H (by decide : 0<6) hE).2
    rw [hr] at hc ⊢
    unfold L at hc
    have hx : GridSpan 5 10 21 31 := covered
      (l:=[⟨13,19,1,[⟨4,1,1,5,13,1⟩,⟨3,1,1,7,9,2⟩]⟩,
      ⟨2,3,4,[⟨4,1,1,1,13,1⟩,⟨3,1,1,1,9,2⟩]⟩])
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact grid_of_complex (span_project_last (by omega) (complex_of_grid hx))
  · rcases (show b=6 ∨ b=7 ∨ b=8 ∨ b=9 by omega) with rfl|rfl|rfl|rfl
    · exact all_grid_6_6 H
    · exact all_grid_6_7 H
    · exact all_grid_6_8 H
    · exact all_grid_6_9 H
  · rcases (show b=7 ∨ b=8 by omega) with rfl|rfl
    · exact all_grid_7_7 H
    · exact all_grid_7_8 H

theorem sixth (H : Strict a b c) (hE : deficit a b c=L a b+6) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  by_cases ht : a=4
  · subst a
    exact RectangularH3.Four.Jet.four_complete b c H
  by_cases hw : 14≤L a b
  · exact star_six H hE (by omega) hw
  exact six_small H hE (by omega) (by omega)

#print axioms six_wide
#print axioms star_six
#print axioms sixth

theorem strict_through_sixth (H : Strict a b c) (hE : deficit a b c≤ L a b+6) :
    GridSpan a b c (expected a b c) := by
  by_cases h : deficit a b c≤ L a b+5
  · exact strict_through_fifth H h
  exact sixth H (by omega)

theorem inclusive_through_sixth (H : Inclusive a b c) (hE : deficit a b c≤ L a b+6) :
    GridSpan a b c (expected a b c) := by
  rcases inclusive_cases H with hs|hc
  · exact strict_through_sixth hs hE
  exact Boundary.boundary_grid H.first H.ordered₁ hc

theorem exact_iff_above_sixth :
    H3Exact ↔ ∀ a b c, Strict a b c → L a b+6< deficit a b c →
      GridSpan a b c (expected a b c) := by
  refine ⟨fun h a b c hs _ => exact_iff_grid.mp h a b c hs, ?_⟩
  intro h
  apply exact_iff_grid.mpr
  intro a b c hs
  by_cases hd : deficit a b c ≤ L a b+6
  · exact strict_through_sixth hs hd
  exact h a b c hs (by omega)

#print axioms strict_through_sixth
#print axioms inclusive_through_sixth
#print axioms exact_iff_above_sixth
end RectangularH3.AxisGraph.Many
