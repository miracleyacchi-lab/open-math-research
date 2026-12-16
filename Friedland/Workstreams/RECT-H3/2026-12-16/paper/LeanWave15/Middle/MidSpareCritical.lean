import MidSpareBudget
import UniformShape

/-! Exact ceiling bounds for slicing on the first or the middle axis.
No floating-point room comparison or implicit genericity is used. -/
namespace RectangularH3.Packet.Multi.Spare
open scoped Nat

def Slice (a b c r : ℕ) : Prop := b*c≤r+(r/a)*L b c

theorem ceiling_bounds {a b c : ℕ} (h : Strict a b c) :
    let r := expected a b c
    let D := a+b+c-2
    c<r ∧ r<a*b ∧ a*b*c≤D*r ∧ D*r<a*b*c+D := by
  intro r D
  have hb := h.ordered₂
  have ha := h.first
  have hr : 0<r ∧ r<a*b := expected_pos_lt_product h
  have hD : 0<D := by unfold D; omega
  obtain ⟨hl,hu⟩ := (ceil_eq_iff hD hr.1).mp (rfl : a*b*c ⌈/⌉ D = r)
  have hup : D<a*b := by
    have H := Packet.Multi.upper_room h
    unfold D
    unfold L at H
    omega
  have hc : c<r := by
    by_contra! hh
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hup (show 0<c by omega)))
      (hu.trans (Nat.mul_le_mul_left _ hh))
  have hd := Nat.add_lt_add_right hl D
  rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hr.1] at hd
  exact ⟨hc,hr.2,hu,hd⟩

theorem spare_le_one {a b c r m : ℕ} (ha : 4≤a) (hb : 4≤b) (hac : a<c)
    (hhi : (a+b+c-2)*r<a*b*c+(a+b+c-2))
    (hbudget : b*c≤r+m*L b c) : r≤a*m+1 := by
  let D := a+b+c-2
  let l := L b c
  have hD : D=a+l := by unfold D l L; omega
  have hl : a≤l := by unfold l L; omega
  by_contra! h
  have h₁ : a*b*c≤a*r+a*m*l := by
    calc
      _ = a*(b*c) := Nat.mul_assoc .. 
      _ ≤ a*(r+m*l) := Nat.mul_le_mul_left _ hbudget
      _ = _ := by ring
  have h₂ := Nat.mul_le_mul_right l (show a*m+2≤r by omega)
  rw [Nat.add_mul] at h₂
  change D*r<a*b*c+D at hhi
  rw [hD,Nat.add_mul,Nat.mul_comm l r] at hhi
  omega

theorem twice_lt {a b c r m : ℕ} (ha : 4≤a) (hac : a<c) (hbc : b<c)
    (hhi : (a+b+c-2)*r<a*b*c+(a+b+c-2)) (hm : a*m≤r) :
    2*m<c := by
  let D := a+b+c-2
  have hD : 2*b+3≤D := by unfold D; omega
  have hc : D≤3*c := by unfold D; omega
  have hl : 2*(a*b*c+D)≤(a*c)*D := by
    have h' := Nat.mul_le_mul_right c ha
    calc
      _ = 2*(a*b*c)+2*D := Nat.mul_add .. 
      _ ≤ 2*(a*b*c)+3*(a*c) := Nat.add_le_add_left (by omega) _
      _ = (a*c)*(2*b+3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  by_contra! h
  have hh : (a*c)*D≤2*(D*r) := by
    calc
      _ ≤ (a*(2*m))*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a h)
      _ = 2*(D*(a*m)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left D hm)
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hhi (by decide : 0<2))) (hl.trans hh)

theorem grid_slice_given {a b c r : ℕ} (ha : 4≤a) (hb : 4≤b) (hac : a<c) (hbc : b<c)
    (hcr : c<r) (hr : r<a*b)
    (hhi : (a+b+c-2)*r<a*b*c+(a+b+c-2))
    (hbudget : Slice a b c r) : GridSpan a b c r := by
  have hm : a*(r/a)≤r := Nat.mul_div_le _ _
  have hb' : r/a<b := Nat.lt_of_mul_lt_mul_left (hm.trans_lt hr)
  have hc := twice_lt ha hac hbc hhi hm
  have h₁ : r≤a*(r/a)+1 := spare_le_one ha hb hac hhi hbudget
  exact grid_budget (by omega) (by omega) hm hb' hc (by omega) hbudget

/-- Either of the first two axes can be used as the owner axis. -/
theorem grid_slice {a b c : ℕ} (h : Strict a b c)
    (hs : Slice a b c (expected a b c) ∨ Slice b a c (expected a b c)) :
    GridSpan a b c (expected a b c) := by
  have ha := h.first
  have hab := h.ordered₁
  have hbc := h.ordered₂
  obtain ⟨hcr,hr,_,hhi⟩ := ceiling_bounds h
  rcases hs with h₁|h₂
  · exact grid_slice_given ha (ha.trans hab) (hab.trans_lt hbc) hbc hcr hr hhi h₁
  apply Boundary.Matching.swap_first
  apply grid_slice_given (ha.trans hab) ha hbc (hab.trans_lt hbc) hcr _ _ h₂
  · rwa [Nat.mul_comm b a]
  rwa [Nat.add_comm b a,Nat.mul_comm b a]

#print axioms grid_slice_given
#print axioms grid_slice
end RectangularH3.Packet.Multi.Spare
