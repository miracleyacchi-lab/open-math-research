import PackedWindowGrid

namespace RectangularH3.QuotientBinary
open FastBinary (Tree)

/-- Verification may use any positive window width, truncating the final
window. The window checks certify the original grid as stated, not a
replacement rank notion. -/
theorem grid_of_uniform_windows {D : Reduced} {X Y : Tree}
    {a b c e r W w : ℕ} (hw : 0<w)
    (hpos : 0<a*b*c) (ho : checkOld D.d a b e r=true)
    (hx : labelsCheck D.d.x X a r=true) (hy : labelsCheck D.d.y Y b r=true)
    (hp : ∀ q<e, labelsRow D X Y a b q=true)
    (hb : checksBounds D.d W a b r=true)
    (hW : ∀ q<e, ∀ j, j*w<c →
      windowCheck D W a b c r q (j*w) (min w (c-j*w))=true) :
    GridSpan a b c r := by
  refine grid_of_label_output (D:=D) (X:=X) (Y:=Y)
    (a:=a) (b:=b) (c:=c) (e:=e) (r:=r) hpos ho hx hy hp ?_
  intro q hq k hk
  let j := k/w
  let u := k%w
  let o := j*w
  have he : o+u=k := by
    dsimp [o,j,u]
    simpa only [Nat.mul_comm (k/w) w] using Nat.div_add_mod k w
  have hoc : o<c := by omega
  have hu : u<min w (c-o) := lt_min (Nat.mod_lt k hw) (by omega)
  have hs := window_sound (D:=D) (W:=W) (a:=a) (b:=b) (c:=c) (r:=r)
      (q:=q) (off:=o) (n:=min w (c-o)) (k:=u) hb (hW q hq j hoc) hu
  exact he ▸ hs

#print axioms grid_of_uniform_windows
end RectangularH3.QuotientBinary
