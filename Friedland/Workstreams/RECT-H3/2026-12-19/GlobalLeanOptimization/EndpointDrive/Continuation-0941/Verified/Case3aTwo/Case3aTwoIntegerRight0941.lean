import Case3aTwoInteger0941

namespace RectangularH3.Backwards107

/-- The only formats not taken by the three-colour chart on the second
normal layer have odd L and are the last point of their critical interval. -/
theorem case3a_two_integer_miss_is_odd_right_0941 {a b c : ℕ}
    (hs : Strict a b c) (ha : 13 ≤ a)
    (hf : deficit a b c=L a b+2) (hh : 2*deficit a b c≤3*b)
    (hm : ¬ sharedSpineCase3aTwoIntegerHit0941 a b c) :
    L a b%2=1 ∧ c=expected a b c*L a b/deficit a b c := by
  let l := L a b
  let e := deficit a b c
  let r := expected a b c
  let q := l/2
  have hne : l%2≠0 := by
    intro hz
    exact hm ⟨ha,hf,hh,by simpa [l] using (show (r-c)*(l%2)≤r*l-e*c by rw [hz,Nat.mul_zero]; omega)⟩
  have hod : l%2=1 := by omega
  have hL : l=2*q+1 := by dsimp [q]; omega
  have hE : e=2*q+3 := by change e=l+2 at hf; omega
  have he0 : 0<e := by omega
  have h2 : 0<(2:ℕ) := by decide
  obtain ⟨hc,hbgt⟩ := AxisGraph.budget hs h2 hf
  change c≤r at hc
  have hcritical : e*c≤r*l := by simpa [e,r,l,hf] using hbgt
  have hcle : c≤r*l/e := (Nat.le_div_iff_mul_le he0).mpr (by rwa [Nat.mul_comm])
  refine ⟨hod, ?_⟩
  change c=r*l/e
  by_contra hn
  have hnx : c+1≤r*l/e := by omega
  have hnx' : (c+1)*e≤r*l := (Nat.le_div_iff_mul_le he0).mp hnx
  have hsum : a+b=2*q+3 := by dsimp [l,L] at hL; have hb := hs.ordered₁; omega
  have ha' : a≤q+1 := by have hb := hs.ordered₁; omega
  have hb' : b≤e := by omega
  have hRle : r≤a*b := by
    have heDef : e=a*b-r := rfl
    omega
  have hRe : r≤e*(q+1) := hRle.trans
    (by simpa only [Nat.mul_comm e] using Nat.mul_le_mul ha' hb')
  have hpaid : e*((c+1)*(q+1)) ≤ (r*l)*(q+1) := by
    calc
      _ = ((c+1)*e)*(q+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hnx'
  have heq : (r*l)*(q+1) = e*(r*q)+r := by rw [hE,hL]; ring
  have hsplit : e*((c+1)*(q+1)) = e*(c*(q+1))+e*(q+1) := by ring
  rw [heq,hsplit] at hpaid
  have hm0 : e*(c*(q+1))≤e*(r*q) := by omega
  have hm1 : c*(q+1)≤r*q := Nat.le_of_mul_le_mul_left hm0 he0
  have hsum' : (r-c)*q+c*q=r*q := by rw [←Nat.add_mul,Nat.sub_add_cancel hc]
  have hcost : c≤(r-c)*q := by rw [Nat.mul_add,Nat.mul_one] at hm1; omega
  have hlarge : 2≤q := by dsimp [q,l,L]; have hb := hs.ordered₁; omega
  have hlq : 2*q≤l := by omega
  have hsl := ((AxisGraph.integral_iff h2 hc hbgt).mp ⟨q,hlarge,hlq,hcost⟩).2
  exact hm ⟨ha,hf,hh,by simpa [hf] using hsl⟩

#print axioms case3a_two_integer_miss_is_odd_right_0941

end RectangularH3.Backwards107
