import Early39Boundary
import Early39Graded

/-!
A width and area criterion simultaneous over all aspect ratios. No
upper bound on the excess d occurs. A single complete period
pays a single central binomial fee; every truncated period
follows by literal column and row restriction.
-/
namespace RectangularH3.AxisGraph.Many
open Split
variable {a b c R d s h u q : ℕ}

theorem exact_power (H : Strict a b c) (hE : deficit a b c=L a b+d)
    (hd : 3≤ d) (hs : 2≤ s) (hsd : s≤ d) (hq : 3≤ q) (hsq : s≤ q)
    (hl : L a b=d*q+s) (hh : 0< h) (hu : 0< u) (hle : u≤ s) (heq : h*s=d*u)
    (hsize : h*(q+1)+u+toll d≤ expected a b c+1)
    :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  have hb := H.ordered₁
  have hd' : 0< d := by omega
  have hR : a*b=expected a b c+(L a b+d) := by unfold deficit at hE;omega
  have hw : h*s-(u-1)*d=d := by
    rw [heq,Nat.sub_mul,one_mul,Nat.mul_comm d]
    have hge : d≤ u*d := by simpa using Nat.mul_le_mul_right d hu
    omega
  have full := seam_block ha hb hd hs hsd hq (by omega) (hle.trans hsq) hl hR hu hle
    heq.ge (by rwa [hw])
  have he : h*s/d=u := by rw [heq,Nat.mul_div_cancel_left u hd']
  have := toll_pos d
  refine strict_blocks H hE hd (by omega : 2≤ q) hl hh he (by omega) full ?_ (exact_fit H hE hd' hl hh heq)
  let j := (expected a b c-c)%h
  dsimp
  intro _hv
  have hj : j< h := Nat.mod_lt _ hh
  have hu' : j*s/d≤ u :=
    (Nat.div_le_div_right (Nat.mul_le_mul_right s hj.le)).trans he.le
  exact seam_prefix ha hb hd hs hsd hq (by omega) (hle.trans hsq) hl hR hu hle
    heq.ge (by rwa [hw]) hj.le hu' (Nat.mul_div_le _ _)

theorem power_area (H : Strict a b c) (hE : deficit a b c=L a b+d) (hd : 3≤ d)
    (hL : d*max 3 (d-1)≤ L a b)
    (harea : 2*(L a b+d)+toll d≤ a*b+1) :
    GridSpan a b c (expected a b c) := by
  let q := L a b/d
  let s := L a b%d
  have hs : s< d := Nat.mod_lt _ (by omega)
  have hq : max 3 (d-1)≤ q := (Nat.le_div_iff_mul_le (by omega : 0< d)).mpr
    (by rwa [Nat.mul_comm])
  have he : L a b=d*q+s := (Nat.mod_add_div (L a b) d).symm.trans (Nat.add_comm _ _)
  by_cases hz : s=0
  · have hl : d< L a b := by
      have := Nat.mul_le_mul_left d (show 2≤ q by omega)
      omega
    exact strict_dvd H hd hE hl ⟨q,by omega⟩
  by_cases ho : s=1
  · exact Pivot.strict_pivot H hE hd (by omega : 3≤ q) (by omega)
  have hr : a*b=expected a b c+(L a b+d) := by unfold deficit at hE;omega
  have hn : d*(q+1)+s=L a b+d := by rw [he];ring
  exact exact_power H hE hd (by omega : 2≤ s) hs.le (by omega : 3≤ q) (by omega) he
    (by omega : 0< d) (by omega : 0< s) le_rfl rfl (by omega)

theorem power_rectangle (H : Strict a b c) (hE : deficit a b c=L a b+d) (hd : 3≤ d)
    (hL : d*max 3 (d-1)≤ L a b)
    (harea : 2*d+toll d≤(a-2)*(b-2)+1) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  have hb := H.ordered₁
  have hx : (a-2)*(b-2)+2*L a b=a*b := by
    have hl : L a b=(a-2)+(b-2)+2 := by unfold L;omega
    calc
      _ = (a-2+2)*(b-2+2) := by rw [hl];ring
      _ = _ := by rw [Nat.sub_add_cancel (show 2≤ a by omega),
        Nat.sub_add_cancel (show 2≤ b by omega)]
  exact power_area H hE hd hL (by omega)

theorem power_long (H : Strict a b c) (hE : deficit a b c=L a b+d) (hd : 3≤ d)
    (hL : d*max 3 (d-1)≤ L a b) (hw : 2*d+toll d+7≤2*L a b) :
    GridSpan a b c (expected a b c) := by
  have ha := H.first
  have hb := H.ordered₁
  have hx : 4*a+4*b≤ a*b+16 := by
    have hz := Nat.mul_le_mul_right (b-4) ha
    rw [Nat.mul_sub,Nat.mul_sub] at hz
    have hy := Nat.mul_le_mul_left a (show 4≤ b by omega)
    omega
  apply power_area H hE hd hL
  unfold L at hw ⊢
  omega

#print axioms exact_power
#print axioms power_area
#print axioms power_rectangle
#print axioms power_long
end RectangularH3.AxisGraph.Many
