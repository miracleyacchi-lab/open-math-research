import FanGrid26
import FanRouting26
import A4ManyRank

namespace RectangularH3.OneSided.Many.Fan.Uniform
noncomputable section
variable {m d s u n : ℕ}

theorem actual (C : Plan m d s u) (hm : 0<m) (w : 2*m≤n) :
    let b := (m+2)*n+(2*s+u)
    GridSpan 4 b (b+m+2) (2*b+m) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hres := slices (by omega : 0<n) (g C) (tag C) (fun _ _ => rfl)
    (routes C (by omega) w)
  have hcard : Fintype.card (B s)=s-1 := Fintype.card_fin _
  rw [hcard,Fintype.card_fin] at hres
  have he : (m+2)*n+2+(s-1)*2+u=(m+2)*n+(2*s+u) := by have := C.pairs;omega
  rw [he] at hres
  exact hres

theorem critical (C : Plan m d s u) (b : ℕ) (hm : 0<m)
    (hr : b%(m+2)=2*s+u) (w : 2*m≤b/(m+2)) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  have he := Nat.mod_add_div b (m+2)
  rw [hr,add_comm] at he
  have hmul := Nat.mul_le_mul_left (m+2) w
  have hb : 4≤b := by nlinarith
  have hc : m*(m+4)<2*b+m+4 := by nlinarith
  rw [(long_rank_iff b m hb).mpr hc,←he]
  exact actual C hm w

/-- Second highest residue, all parities, arbitrarily many owners. -/
theorem second_top (b m : ℕ) (hm : 2≤m) (hr : b%(m+2)=m)
    (w : 2*m≤b/(m+2)) : GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  have h : Plan m 2 (m/2) (m%2) := by constructor <;> omega
  exact critical h b (by omega) (by omega) w

/-- Three pure slots: every pair and transfer is assigned to a genuine row. -/
theorem third_top (b m : ℕ) (hm : 3≤m) (hr : b%(m+2)=m-1)
    (hc : m%3≠2) (w : 2*m≤b/(m+2)) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  have h : Plan m 3 (m/3) (m-1-2*(m/3)) := by constructor <;> omega
  exact critical h b (by omega) (by omega) w

#print axioms actual
#print axioms critical
#print axioms second_top
#print axioms third_top
end
end RectangularH3.OneSided.Many.Fan.Uniform
