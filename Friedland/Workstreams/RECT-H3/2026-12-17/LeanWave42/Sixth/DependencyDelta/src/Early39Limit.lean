import Early39Painted
import Early39ThresholdPower

/-! The seam fee applies once to a coloured block; for every
subsequent truncation project the original full-row witness. -/
namespace RectangularH3.AxisGraph.Many
open Split
variable {a b c q d s h u j R v : ℕ}

theorem painted_slice (ha : 4≤ a) (hb : a≤ b) (hq : 2≤ q) (hd : q+1< d)
    (hu : u≤ d+1) (hn : d+1+u≤ b)
    (hL : L a b=d*q+(q+1)) (hR : a*b=R+(L a b+d))
    (hdeal : d*u≤ h*(q+1))
    (hsize : h*(q+1)+u+toll (h*(q+1)-(u-1)*d)≤ R+1)
    (hj : j≤ h) (hv : v≤ u) (hc : d*v≤ j*(q+1)) :
    Block a b R (j*(q+1)+v) j := by
  obtain ⟨π,M,⟨hoff,hh⟩,g,hg⟩ := painted_overlap ha hb hq hd hu hn hL hR hdeal
  have he : L a b+d=Fintype.card (Fin (q+1))*d+(q+1) := by rw [Fintype.card_fin,hL];ring
  have hz (i : Fin h) (t : Fin u) (hi : j≤ i.val) (ht : t.val< v) : M i t=0 :=
    hh i t ((Nat.mul_le_mul_left d ht).trans (hc.trans (Nat.mul_le_mul_right _ hi)))
  simpa only [Fintype.card_fin] using restrict_side ha hb hR he π.injective hg hoff
    (by simpa only [Fintype.card_fin] using hsize) hj hv hz

theorem painted_charge (H : Strict a b c) (hE : deficit a b c=L a b+d)
    (hq : 2≤ q) (hd : q+1< d) (hu : u≤ d+1) (hn : d+1+u≤ b)
    (hL : L a b=d*q+(q+1)) (hh : 0< h) (he : h*(q+1)/d=u)
    (hsize : h*(q+1)+u+toll (h*(q+1)-(u-1)*d)≤ expected a b c+1)
    (hcap : let D := expected a b c-c
            expected a b c≤ D/h*(h*(q+1)+u)+D%h*(q+1)+(D%h*(q+1))/d) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  have hb := H.ordered₁
  have hR : a*b=expected a b c+(L a b+d) := by unfold deficit at hE;omega
  have hdeal : d*u≤ h*(q+1) := by rw [←he];exact Nat.mul_div_le _ _
  have := toll_pos (h*(q+1)-(u-1)*d)
  refine strict_blocks H hE (by omega) hq hL hh he (by omega)
    (painted_block ha hb hq hd hu hn hL hR hdeal hsize) ?_ hcap
  let j := (expected a b c-c)%h
  dsimp
  intro _
  have hj : j≤ h := (Nat.mod_lt _ hh).le
  have hv : j*(q+1)/d≤ u := (Nat.div_le_div_right (Nat.mul_le_mul_right (q+1) hj)).trans he.le
  exact painted_slice ha hb hq hd hu hn hL hR hdeal hsize hj hv (Nat.mul_div_le _ _)

theorem painted_grid (H : Strict a b c) (hE : deficit a b c=L a b+d)
    (hq : 2≤ q) (hd : q+1< d) (hn : d+1+(q+1)≤ b)
    (hL : L a b=d*q+(q+1)) (hs : 2*(L a b+d)+toll d≤ a*b+1) :
    GridSpan a b c (expected a b c) := by
  have hp : 0< d := by omega
  have hR : a*b=expected a b c+(L a b+d) := by unfold deficit at hE;omega
  refine painted_charge H hE hq hd (by omega : q+1≤ d+1) hn hL hp
    (Nat.mul_div_cancel_left _ hp) ?_ (exact_fit H hE hp hL hp rfl)
  have he : d*(q+1)+(q+1)=L a b+d := by rw [hL];ring
  have hw : d*(q+1)-(q+1-1)*d=d := by
    rw [Nat.add_sub_cancel,Nat.mul_succ,Nat.mul_comm q]
    omega
  rw [hw]
  omega

/-- One unrestricted-aspect criterion with no further parameter
conditions, even for the terminal remainder q+1. -/
theorem rainbow_area (H : Strict a b c) (hE : deficit a b c=L a b+d) (hd : 3≤ d)
    (hL : d*max 3 (d-2)≤ L a b)
    (harea : 2*(L a b+d)+toll d≤ a*b+1) :
    GridSpan a b c (expected a b c) := by
  let q := L a b/d
  let s := L a b%d
  have hs : s< d := Nat.mod_lt _ (by omega)
  have hq : max 3 (d-2)≤ q := (Nat.le_div_iff_mul_le (by omega : 0< d)).mpr
    (by rwa [Nat.mul_comm])
  have he : L a b=d*q+s := (Nat.mod_add_div (L a b) d).symm.trans (Nat.add_comm _ _)
  by_cases hz : s=0
  · have hl : d< L a b := by
      have := Nat.mul_le_mul_left d (show 2≤ q by omega)
      omega
    exact strict_dvd H hd hE hl ⟨q,by omega⟩
  by_cases ho : s=1
  · exact Pivot.strict_pivot H hE hd (by omega : 3≤ q) (by omega)
  by_cases hc : s≤ q
  · have hr : a*b=expected a b c+(L a b+d) := by unfold deficit at hE;omega
    have hn : d*(q+1)+s=L a b+d := by rw [he];ring
    exact exact_power H hE hd (by omega : 2≤ s) hs.le (by omega : 3≤ q) hc he
      (by omega : 0< d) (by omega : 0< s) le_rfl rfl (by omega)
  have heq : s=q+1 := by omega
  have hb := H.ordered₁
  have hl : L a b=d*q+(q+1) := by omega
  refine painted_grid H hE (by omega : 2≤ q) (by omega) ?_ hl harea
  have := Nat.mul_le_mul_left d (show 3≤ q by omega)
  unfold L at hl
  omega

#print axioms painted_slice
#print axioms painted_charge
#print axioms painted_grid
#print axioms rainbow_area
end RectangularH3.AxisGraph.Many
