import WideTorus37
import WidePencil37
import SplitFin26

/-! Exact three-row mixed-arm interpolation at both arbitrary widths. -/
namespace RectangularH3.Wide29.Pulse
open Split26
variable {b c r s : ℕ}

theorem separate (hb : 0<b) (hc : 0<c) (hr : r≤b) (hs : s≤c)
    (hv : b*c≤r*c+s*b) (T : Plane b c) (Y : Btest hc s T) (Z : Ctest hb r T) :
    T=0 := by
  have hz : ∀ u v, T (0,u,v)=0 := by
    apply torus hb hc hr hs hv (fun u v => T (0,u,v))
    · intro t k
      rw [row_shift Z,←col_shift Y (hit hb t) k]
      exact row_mark Z t _
    · intro j t
      rw [row_shift Z,←col_shift Y j (hit hc t)]
      exact col_mark Y j t
  funext ⟨i,j,k⟩
  simp only [Pi.zero_apply]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact hz j k
  · rw [←row_shift Z];exact hz _ _
  · obtain ⟨v,rfl⟩ := (finRotate c).surjective k
    rw [col_shift Y];exact hz _ _

theorem balanced_three (hb : 0<b) (hc : 0<c) (hr : r≤b) (hs : s≤c)
    (hv : b*c≤r*c+s*b) :
    NatRealized 3 b c 0 0 (c+s) (b+r) := by
  have H : Realized (Fin 3) (Fin b) (Fin c) (Fin 0) (Fin 0)
      (Labels c s) (Labels b r) :=
    Chain.pure_from_dual xb (zb hc) xc (yc hb) (separate hb hc hr hs hv)
  exact realized_relabel (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)
    finSumFinEquiv.symm finSumFinEquiv.symm H

#print axioms separate
#print axioms balanced_three
end RectangularH3.Wide29.Pulse
