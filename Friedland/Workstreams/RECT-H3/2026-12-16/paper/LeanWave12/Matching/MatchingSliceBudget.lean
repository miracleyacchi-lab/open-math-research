import MatchingSliceGlue
import PlateauEndpoint

namespace RectangularH3.Boundary.Matching
open scoped Nat

theorem finite_budget {a b t r : ℕ} (ha : 2*t≤a) (hb : 2*t≤b)
    (hL : 2≤a+b) (hr : r+t*L a b≥a*b) :
    (a-t)*(b-t)-t*t≤r-2*t := by
  have hA : ((a-t:ℕ):ℤ)=(a:ℤ)-t := by omega
  have hB : ((b-t:ℕ):ℤ)=(b:ℤ)-t := by omega
  have H : ((a-t)*(b-t):ℕ)+2*t+t*L a b = a*b+t*t := by
    have hLi : (L a b:ℤ)=(a:ℤ)+b-2 := by unfold L; omega
    have HZ : ((a-t:ℕ):ℤ)*((b-t:ℕ):ℤ)+2*(t:ℤ)+(t:ℤ)*L a b =
        (a:ℤ)*b+(t:ℤ)*t := by
      rw [hA,hB,hLi]
      ring
    exact_mod_cast HZ
  omega

theorem grid_of_matching_budget {a b c r t : ℕ} (ha : 2*t≤a) (hb : 2*t≤b)
    (hc : 2≤c) (hL : 2≤a+b) (hslots : c*t≤r) (h : a*b≤r+t*L a b) :
    GridSpan a b c r :=
  matching_grid ha hb hc hslots (finite_budget ha hb hL h)

theorem grid_of_equal_budget {a b c t : ℕ} (hs : Strict a b c)
    (ht : 2*t≤a) (hE : deficit a b c=t*L a b) :
    GridSpan a b c (expected a b c) := by
  have ha := hs.first
  have hb := hs.ordered₁
  have hc := hs.ordered₂
  let r := expected a b c
  have hr := expected_pos_lt_product hs
  have hLp : 0<L a b := by unfold L; omega
  have H : (deficit a b c)*c≤r*L a b :=
    ((critical_plateau (by omega) hr.1 hr.2.le (by omega : 0<L a b+c)).mp rfl).2
  rw [hE,show t*L a b*c=(c*t)*L a b by ring] at H
  have hs' : c*t≤r := Nat.le_of_mul_le_mul_right H hLp
  have hT : r+t*L a b=a*b := by
    rw [← hE]
    dsimp [r,deficit]
    omega
  exact grid_of_matching_budget ht (ht.trans hb) (by omega) (by omega) hs' hT.ge

/-- A middle/third swap costs no extra interpolation or certificate. -/
theorem swap_last {a b c r : ℕ} (h : GridSpan a c b r) : GridSpan a b c r := by
  unfold GridSpan at h ⊢
  rw [Nat.mul_right_comm a c b] at h
  obtain ⟨x,z,y,hh⟩ := h
  refine ⟨x,y,z,fun T => ?_⟩
  obtain ⟨u,w,v,he⟩ := hh (fun i k j => T i j k)
  refine ⟨u,v,w,fun i j k => ?_⟩
  exact (he i k j).trans (Finset.sum_congr rfl (fun _ _ => by ring))

/-- Vertex marks can be taken along the middle axis whenever the same
exact budget fits; no ordering assumption is used in the construction. -/
theorem grid_of_middle_matching {a b c r t : ℕ}
    (ha : 2*t≤a) (hc : 2*t≤c) (hb : 2≤b)
    (hL : 2≤a+c) (hslots : b*t≤r) (h : a*c≤r+t*L a c) :
    GridSpan a b c r :=
  swap_last (grid_of_matching_budget ha hc hb hL hslots h)

#print axioms grid_of_equal_budget
#print axioms grid_of_middle_matching
end RectangularH3.Boundary.Matching
