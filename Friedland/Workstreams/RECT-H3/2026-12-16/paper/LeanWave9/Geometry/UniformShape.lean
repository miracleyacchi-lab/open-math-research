import PlateauEndpoint

/-! Pure arithmetic, with no geometry in the proof term. -/
namespace RectangularH3.Packet.Multi
open scoped Nat

theorem upper_room {a b c : ℕ} (h : Strict a b c) : L a b+c<a*b := by
  have ha := h.first
  have hb := h.ordered₁
  have he : a*b=(a-1)*(b-1)+(a-1)+(b-1)+1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  have hs := h.upper
  unfold L Upper at *
  omega

theorem shape_budget {a b c m : ℕ} (ha : 4≤a) (hb : 4≤b) (hbc : b<c)
    (hl : L a b≤c) (hupper : L a b+c<a*b) (hr : expected a b c=a*m)
    (hp : 0<expected a b c ∧ expected a b c<a*b) :
    (0<m ∧ m<b ∧ b≤2*m ∧ 2*m<c ∧ c<a*m) ∧ (b-m)*c≤m*L a b := by
  let l := L a b
  have hl' : l+2=a+b := by dsimp [l,L]; omega
  have hden : a+b+c-2=l+c := by omega
  have hcp : 0<c := by omega
  have hap : 0<a := by omega
  have hdenp : 0<l+c := by omega
  rw [hr] at hp
  have hh := (ceil_eq_iff hdenp hp.1).1 (by rwa [← hden,← expected])
  have S : a*b*c ≤ (l+c)*(a*m) := hh.2
  have T : (l+c)*(a*m) < a*b*c+(l+c) := by
    have he := Nat.add_lt_add_right hh.1 (l+c)
    rwa [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp.1] at he
  have hm : 0<m := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at hp
    exact (lt_irrefl _ hp.1)
  have hmb : m<b := Nat.lt_of_mul_lt_mul_left hp.2
  have hC : c<a*m := by
    have hupper' : l+c<a*b := hupper
    have he := Nat.mul_lt_mul_of_pos_right hupper' hcp
    by_contra! hc
    exact (not_le_of_gt he) (S.trans (Nat.mul_le_mul_left _ hc))
  have hb2 : b≤2*m := by
    have he : l+c≤c+c := by
      change l≤c at hl
      omega
    have hg : (a*c)*b ≤ (a*c)*(2*m) := calc
      (a*c)*b = a*b*c := by ac_rfl
      _ ≤ (l+c)*(a*m) := S
      _ ≤ (c+c)*(a*m) := Nat.mul_le_mul_right _ he
      _ = (a*c)*(2*m) := by ring
    exact Nat.le_of_mul_le_mul_left hg (Nat.mul_pos hap hcp)
  have hcm : 2*m<c := by
    by_contra! H
    have hz : 2*b+3≤l+c := by omega
    have hlc : l+c≤2*c := by
      change l≤c at hl
      omega
    have lo : a*b*c*2+(l+c)*2≤(a*c)*(l+c) := calc
      _ ≤ a*b*c*2+4*c := by
        apply Nat.add_le_add_left
        exact (Nat.mul_le_mul_right 2 hlc).trans (le_of_eq (by ring))
      _ ≤ a*b*c*2+(a*3)*c := by
        have hA := Nat.mul_le_mul_right 3 ha
        have hB : 4≤a*3 := by omega
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hB) _
      _ = (a*c)*(2*b+3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hz
    have hi : (a*c)*(l+c) ≤ (l+c)*(a*m)*2 := calc
      _ = c*(a*(l+c)) := by ac_rfl
      _ ≤ (2*m)*(a*(l+c)) := Nat.mul_le_mul_right _ H
      _ = _ := by ac_rfl
    have hx : (l+c)*(a*m)*2 < a*b*c*2+(l+c)*2 := calc
      _ < (a*b*c+(l+c))*2 := Nat.mul_lt_mul_of_pos_right T (by decide)
      _ = _ := Nat.add_mul _ _ _
    exact (not_lt_of_ge (lo.trans hi)) hx
  have hsplit : b=m+(b-m) := by omega
  have hbudget' : a*((b-m)*c)≤a*(m*l) := by
    have s1 : a*b*c = a*(m*c)+a*((b-m)*c) := by
      conv_lhs => rw [hsplit]
      ring
    have s2 : (l+c)*(a*m) = a*(m*c)+a*(m*l) := by ring
    rw [s1,s2] at S
    exact Nat.le_of_add_le_add_left S
  exact ⟨⟨hm,hmb,hb2,hcm,hC⟩,Nat.le_of_mul_le_mul_left hbudget' hap⟩

#print axioms upper_room
#print axioms shape_budget
end RectangularH3.Packet.Multi
