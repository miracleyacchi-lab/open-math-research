import Early37RibbonCell

/-!
Slack-aware ribbons. Unlike exact tiled scales, a strip's count of
peeled owners may be rounded downward or upward, subject to its actual
matrix and pure conditions. The excess arm burden is carried to the
outside owner tally, not erased. -/
namespace RectangularH3.Middle37.Flex
open Split26 Wide29 Middle34
variable {a b R Q P w r Y z j k i u v t : ℕ}

structure Frame (a Q P w r Y : ℕ) : Prop where
  marks : r≤P
  paid : r≤Y
  chart : NatRealized a Q w r 0 (Y-r) (P-r)

theorem Frame.add (f : Frame a Q P w r Y) (g : Frame a Q P j k z)
    (h : r+k≤P) : Frame a Q P (w+j) (r+k) (Y+z) := by
  have hr := f.paid
  have hk := g.paid
  refine ⟨h,by omega,?_⟩
  rw [show Y+z-(r+k)=(Y-r)+(z-k) by omega]
  apply realized_nat_split a Q w j r k 0 0 (Y-r) (z-k) (P-(r+k))
  · rw [show P-(r+k)+k=P-r by omega];exact f.chart
  rw [show P-(r+k)+r=P-k by omega];exact g.chart

theorem Frame.zero (a Q P : ℕ) : Frame a Q P 0 0 0 :=
  ⟨Nat.zero_le _,le_rfl,emptyC ..⟩

theorem Frame.times (f : Frame a Q P w r Y) (n : ℕ) (h : n*r≤P) :
    Frame a Q P (n*w) (n*r) (n*Y) := by
  induction n with
  | zero => simpa only [Nat.zero_mul] using zero a Q P
  | succ n ih =>
    rw [Nat.succ_mul] at h
    rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact (ih (by omega)).add f h

/-- Sparse transverse arms with both width orientations, or arbitrary
dimensions if the excess of the arm count over the residual width
does not exceed a-2. -/
theorem transverse {m : ℕ} (ha : 2≤a) (hw : 1≤w) (hY : w≤Y) (hp : m≤z)
    (side : m≤a ∨ w≤a ∨ z-m+2≤a)
    (cost : a*m*w≤m*Y+w*z) : NatRealized a m w 0 0 Y z := by
  by_cases hm : m=0
  · subst m;exact realized_bc (emptyC ..)
  rcases side with h|h|h
  · exact Poles.arm_general ha (by omega) h hp hY cost
  · apply realized_bc
    exact Poles.arm_general ha hw h hY hp (by rw [Nat.mul_right_comm,Nat.add_comm];exact cost)
  have hl : z≤a*m := by
    have hv := Nat.mul_le_mul_right m h
    have ht := Nat.le_mul_of_pos_right (z-m) (show 0<m by omega)
    rw [Nat.add_mul] at hv
    omega
  have hd : a*m-z+(m+(z-m))=a*m := by omega
  have hy : (a*m-z)*w≤m*Y := by rw [Nat.sub_mul,Nat.mul_comm z w]; omega
  have G := Poles.excess_band (by omega) h hd hy
  rwa [Nat.add_sub_of_le hp] at G

structure Strip where
  w : ℕ
  r : ℕ
  count : ℕ

def fee (a w : ℕ) := (a-1)*(w-1)+1

def Valid (a Q P : ℕ) (x : Strip) :=
  let w := x.w
  let r := x.r
  let m := Q-r
  let Y := fee a w
  2≤a ∧ 1≤w ∧ r≤Q ∧ Q≤P ∧ r≤Y ∧ w≤Y ∧
  (m≤a ∨ w≤a ∨ P-r-m+2≤a) ∧ a*m*w≤m*Y+w*(P-r)

instance (a Q P : ℕ) (x : Strip) : Decidable (Valid a Q P x) := by
  unfold Valid; infer_instance

theorem Valid.build {x : Strip} (h : Valid a Q P x) :
    Frame a Q P x.w x.r (fee a x.w) := by
  obtain ⟨ha,hw,hr,hp,hy,hY,side,cost⟩ := h
  have g := transverse ha hw hY (by omega : Q-x.r≤P-x.r) side cost
  have hh : fee a x.w-x.r+x.r=fee a x.w := Nat.sub_add_cancel hy
  refine ⟨by omega,hy,?_⟩
  have H := Middle35.marked_layer (w:=x.w) (m:=Q-x.r) (r:=x.r) (z:=P-x.r) (y:=fee a x.w-x.r) (by omega : 1≤a) hh
    (by rw [hh];exact g : NatRealized a (Q-x.r) x.w 0 0 (fee a x.w-x.r+x.r) (P-x.r))
  rwa [Nat.add_sub_of_le hr] at H

def spanW (l : List Strip) := (l.map fun x => x.count*x.w).sum
def owners (l : List Strip) := (l.map fun x => x.count*x.r).sum
def total (a : ℕ) (l : List Strip) := (l.map fun x => x.count*fee a x.w).sum

theorem collected {l : List Strip} (h : l.all (fun x => decide (Valid a Q P x))=true)
    (hr : owners l≤P) : Frame a Q P (spanW l) (owners l) (total a l) := by
  induction l with
  | nil => exact Frame.zero .. 
  | cons x l ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [owners,List.map_cons,List.sum_cons] at hr
    have f := h.1.build.times x.count (le_trans (Nat.le_add_right _ _) hr)
    have g := ih h.2 (le_trans (Nat.le_add_left _ _) hr)
    simpa only [spanW,owners,total,List.map_cons,List.sum_cons] using f.add g hr

theorem Frame.finish (f : Frame a Q P w P Y) (hw : w≤b) (hy : Y≤R)
    (tail : NatRealized a Q (b-w) 0 0 (R-Y) P) : Fits a b R Q P := by
  intro _
  have hp := f.paid
  have G := realized_nat_split a Q w (b-w) P 0 0 0 (Y-P) (R-Y) 0
    (by simpa only [Nat.sub_self,Nat.zero_add] using f.chart)
    (by rwa [Nat.zero_add])
  rw [Nat.add_zero,Nat.add_sub_of_le hw,show Y-P+(R-Y)=R-P by omega] at G
  exact G

def Allowed (a b R Q P : ℕ) (l : List Strip) :=
  let t := b-spanW l
  let y := R-total a l
  l.all (fun x => decide (Valid a Q P x))=true ∧ owners l=P ∧
    spanW l≤b ∧ total a l≤R ∧ 2≤a ∧ Q≤P ∧ t≤y ∧
    (Q≤a ∨ t≤a ∨ P-Q+2≤a) ∧ a*Q*t≤Q*y+t*P

instance (a b R Q P : ℕ) (l : List Strip) : Decidable (Allowed a b R Q P l) := by
  unfold Allowed;infer_instance

theorem Allowed.fits {l : List Strip} (h : Allowed a b R Q P l) :
    Fits a b R Q P := by
  obtain ⟨g,hr,hw,hy,ha,hp,ht,hs,hc⟩ := h
  have f := collected g hr.le
  rw [hr] at f
  apply f.finish hw hy
  by_cases h₀ : b-spanW l=0
  · rw [h₀];exact emptyC ..
  exact transverse ha (by omega) ht hp hs hc

#print axioms Frame.add
#print axioms transverse
#print axioms Valid.build
#print axioms collected
#print axioms Frame.finish
#print axioms Allowed.fits
end RectangularH3.Middle37.Flex

namespace RectangularH3.Middle37.Flex
/-- Two unequal widths at different matrix charges, neither an
integral tiling of the old exact-cost carrier. One spare owner at
the final join, not one spare per cell. -/
theorem unequal : GridSpan 13 13 91 134 := by
  have g : Allowed 13 13 134 13 19 [⟨2,12,1⟩,⟨11,7,1⟩] := by decide +kernel
  exact (g.fits.copies 7).grid (by decide)

#print axioms unequal
end RectangularH3.Middle37.Flex
