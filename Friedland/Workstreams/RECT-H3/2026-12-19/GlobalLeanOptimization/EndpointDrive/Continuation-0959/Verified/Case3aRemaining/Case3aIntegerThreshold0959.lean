import AxisGraphRemainder

namespace RectangularH3.Backwards107

/-- The exact gate for the accepted ordinary integer chart is a single
threshold in c when a,b, and the rank are fixed. No geometry is asserted
above that threshold. -/
theorem case3a_integer_threshold_0959 {a b c f : ℕ}
    (hs : Strict a b c) (ha : 13 ≤ a) (hf0 : 0 < f)
    (hf : deficit a b c = L a b+f) (hh : 2*deficit a b c ≤ 3*b) :
    ((expected a b c-c)*(L a b%f) ≤ expected a b c*L a b-deficit a b c*c) ↔
    c ≤ expected a b c*(L a b/f)/(L a b/f+1) := by
  let l := L a b
  let r := expected a b c
  let q := l/f
  have hb0 := hs.ordered₁
  have hw : 2*f ≤ l := by
    dsimp [l] at *
    unfold L at *
    omega
  obtain ⟨hc,hbud⟩ := AxisGraph.budget hs hf0 hf
  change c ≤ r at hc
  change (l+f)*c≤r*l at hbud
  have hq : 2≤q := (Nat.le_div_iff_mul_le hf0).mpr hw
  have hid : (r-c)*q+c*q = r*q := by rw [←Nat.add_mul,Nat.sub_add_cancel hc]
  have heq : c*(q+1)=c*q+c := by rw [Nat.mul_add,Nat.mul_one]
  rw [hf]
  change ((r-c)*(l%f) ≤ r*l-(l+f)*c) ↔ c≤r*q/(q+1)
  constructor
  · intro h
    obtain ⟨t,_,ht,htc⟩ := (AxisGraph.integral_iff hf0 hc hbud).mpr ⟨hw,h⟩
    have htle : t≤q := (Nat.le_div_iff_mul_le hf0).mpr (by rwa [Nat.mul_comm])
    have hhq := htc.trans (Nat.mul_le_mul_left _ htle)
    apply (Nat.le_div_iff_mul_le ((show 0 < q+1 by omega))).mpr
    omega
  · intro h
    have hhq := (Nat.le_div_iff_mul_le ((show 0 < q+1 by omega))).mp h
    have hcost : c≤(r-c)*q := by omega
    exact ((AxisGraph.integral_iff hf0 hc hbud).mp ⟨q,hq,Nat.mul_div_le l f,hcost⟩).2

theorem case3a_integer_miss_interval_0959 {a b c f : ℕ}
    (hs : Strict a b c) (ha : 13 ≤ a) (hf0 : 0 < f)
    (hf : deficit a b c = L a b+f) (hh : 2*deficit a b c ≤ 3*b)
    (hm : ¬ ((expected a b c-c)*(L a b%f) ≤ expected a b c*L a b-deficit a b c*c)) :
    expected a b c*(L a b/f)/(L a b/f+1) < c ∧
      c≤expected a b c*L a b/deficit a b c := by
  refine ⟨Nat.lt_of_not_ge (fun h => hm ((case3a_integer_threshold_0959 hs ha hf0 hf hh).mpr h)),?_⟩
  have h : 0<deficit a b c := by omega
  have hbud := (AxisGraph.budget hs hf0 hf).2
  exact (Nat.le_div_iff_mul_le h).mpr (by simpa only [mul_comm c, hf] using hbud)

#print axioms case3a_integer_threshold_0959
#print axioms case3a_integer_miss_interval_0959
end RectangularH3.Backwards107
