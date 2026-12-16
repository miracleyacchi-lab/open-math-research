import FanOddRoutes26
import FanTwo26

namespace RectangularH3.OneSided.Many.Fan.Odd
noncomputable section
open TailActual.TopExceptional (M)
open _root_.RectangularH3.OneSided.Many.Fan.Uniform (B)

theorem fringe (n : ℕ) (hn : 0<n) :
    let m := 2*n+1
    let b := (m+2)*n+m
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  let m := M n
  let b := (m+2)*n+m
  change GridSpan 4 b (b+m+2) (expected 4 b (b+m+2))
  have hb : 4≤b := by dsimp [b,m,M];nlinarith
  have hc : m*(m+4)<2*b+m+4 := by dsimp [b,m,M];nlinarith
  rw [(long_rank_iff b m hb).mpr hc]
  have hs := slices hn (tint hn) (tag hn) (fun _ _ => rfl) (routes hn)
  have he : (M n+2)*n+2+(n-1)*2+1=b := by dsimp [b,m,M];omega
  simpa only [B,Fintype.card_fin,he] using hs

theorem second_top_complete (b m : ℕ) (hm : 2≤m) (hr : b%(m+2)=m)
    (hc : m*(m+4)<2*b+m+4) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  rcases Uniform.Single.second_room_or hr hc with h|h
  · exact Uniform.Single.second_top_room b m hm hr h
  let n := b/(m+2)
  have hn : 0<n := by dsimp [n];omega
  have he : b=(m+2)*n+m := by
    have hdiv := Nat.mod_add_div b (m+2)
    rw [hr] at hdiv
    dsimp [n];omega
  have h' : m=2*n+1 := h
  rw [he,h']
  exact fringe n hn

#print axioms fringe
#print axioms second_top_complete
end
end RectangularH3.OneSided.Many.Fan.Odd
