import WideCores34

/-! The width tested here is that of the target itself; neither an
arbitrary lower cutoff nor a family of residual charts is used. -/
namespace RectangularH3.Wide29
open Split26
variable {a b q w p y n : ℕ}

theorem one_anchor_grid (hq : 0<q) (hqa : q≤a) (hp : q≤p)
    (hD : q≤q*a-p) (hw : w≤b)
    (he : (q*a-p)*w=p*(a-2)+q*(p+y)) (g : NatRealized a q w p 0 y 0)
    (hc : (q*a-p)*b≤p*(a-2)+q*(p*n)) : GridSpan a (q*n) b (p*n) := by
  have H := (Nat.mul_le_mul_left (q*a-p) hw).trans hc
  rw [he] at H
  have hc₀ : p+y≤p*n :=
    Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left H) hq
  have core : Core a q p (p*n) 1 := by
    refine ⟨w,y,?_,?_,?_⟩
    · rwa [Nat.mul_one]
    · rwa [Nat.mul_one]
    · simpa only [Nat.mul_one] using g
  have G := block_repeat (core.extend hq hqa hp hD) n (by rw [Nat.one_mul])
  rw [Nat.one_mul] at G
  unfold Block at G
  rw [Nat.sub_self] at G
  have ht : b≤tailCap a q p (p*n) :=
    (Nat.le_div_iff_mul_le (hq.trans_le hD)).mpr (by rwa [Nat.mul_comm])
  exact grid_of_complex (span_project_last ht (complex_of_grid (grid_of_realized G)))

theorem one_anchor_volume (ha : 2≤a) (hq : 0<q) (hqa : q≤a) (hp : q≤p)
    (hD : q≤q*a-p) (hw : w≤b) (hn : 0<n)
    (he : (q*a-p)*w=p*(a-2)+q*(p+y)) (g : NatRealized a q w p 0 y 0)
    (hc : a*(q*n)*b≤(a+q*n-2+b)*(p*n)) : GridSpan a (q*n) b (p*n) := by
  have h := upper_ratio hn (show q*a-p+p=q*a by omega) hc
  apply one_anchor_grid hq hqa hp hD hw he g
  exact h.trans_eq (by rw [show a+q*n-2=a-2+q*n by omega];ring)

#print axioms one_anchor_grid
#print axioms one_anchor_volume
end RectangularH3.Wide29
