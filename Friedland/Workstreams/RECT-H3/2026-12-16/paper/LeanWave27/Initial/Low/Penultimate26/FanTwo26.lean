import FanTwoMap26
import FanGrid26
import A4ManyRank

namespace RectangularH3.OneSided.Many.Fan.Uniform.Single
noncomputable section
variable {m d s u n : ℕ}

theorem geometry (C : Plan m d s u) (hm : 0<m) (h : m≤2*n)
    (hw : d*s≤2*s+u) (hu : u≤1) :
    let b := (m+2)*n+(2*s+u)
    GridSpan 4 b (b+m+2) (2*b+m) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hres := slices (by omega : 0<n) (grp C) (marks C) (fun _ _ => rfl)
    (routes C h hw hu)
  have hcard : Fintype.card (B s)=s-1 := Fintype.card_fin _
  rw [hcard,Fintype.card_fin] at hres
  have he : (m+2)*n+2+(s-1)*2+u=(m+2)*n+(2*s+u) := by have := C.pairs;omega
  rw [he] at hres
  exact hres

theorem second_top_room (b m : ℕ) (hm : 2≤m) (hr : b%(m+2)=m)
    (h : m≤2*(b/(m+2))) : GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  have C : Plan m 2 (m/2) (m%2) := by constructor <;> omega
  have he := Nat.mod_add_div b (m+2)
  rw [hr,add_comm] at he
  have hmul := Nat.mul_le_mul_left (m+2) h
  have hpos : 0<b/(m+2) := by omega
  have hb : 4≤b := by nlinarith
  have hc : m*(m+4)<2*b+m+4 := by nlinarith
  have ha : b=(m+2)*(b/(m+2))+(2*(m/2)+m%2) := by omega
  rw [(long_rank_iff b m hb).mpr hc,ha]
  exact geometry C (by omega) h (by omega) (by omega)

theorem second_room_or {b m : ℕ} (hr : b%(m+2)=m)
    (hc : m*(m+4)<2*b+m+4) :
    m≤2*(b/(m+2)) ∨ m=2*(b/(m+2))+1 := by
  have he := Nat.mod_add_div b (m+2)
  rw [hr] at he
  by_contra! h
  have hi : 2*(b/(m+2))+2≤m := by omega
  nlinarith [Nat.mul_le_mul_left (m+2) hi]

theorem second_top_even (b m : ℕ) (hm : 2≤m) (hr : b%(m+2)=m)
    (he : Even m) (hc : m*(m+4)<2*b+m+4) :
    GridSpan 4 b (b+m+2) (expected 4 b (b+m+2)) := by
  obtain ⟨x,hx⟩ := he
  apply second_top_room b m hm hr
  rcases second_room_or hr hc with h|h <;> omega

#print axioms geometry
#print axioms second_top_room
#print axioms second_top_even
end
end RectangularH3.OneSided.Many.Fan.Uniform.Single
