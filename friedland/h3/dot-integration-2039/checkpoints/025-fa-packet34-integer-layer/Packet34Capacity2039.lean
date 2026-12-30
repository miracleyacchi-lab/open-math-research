import Packet34Arith2039

namespace FAHall2039
set_option Elab.async false

theorem wholeOK_le {d ell ell' : ℕ} {A : List ℕ}
    (larger : ell≤ell') (ok : wholeOK d ell A) : wholeOK d ell' A := by
  unfold wholeOK
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨l,r⟩ := wholeOK_mem ok hx
  exact decide_eq_true_iff.mpr ⟨l,by omega⟩

/-- The same actual lists and mask can be used at larger receiver depths.
Only the capacity inequalities change; no payment recomputation. -/
theorem packet34_capacity
    {d M ellA ellB ellA' ellB' y : ℕ} {A B : List ℕ} {p q mask : ℕ}
    (ha : ellA≤ellA') (hb : ellB≤ellB')
    (ok : Packet34PlanOK d M ellA ellB y A B p q mask) :
    Packet34PlanOK d M ellA' ellB' y A B p q mask := by
  obtain ⟨hd,hA,hB,shape,hm,ht,hsel,hy⟩ := ok
  refine ⟨hd,wholeOK_le ha hA,wholeOK_le hb hB,?_,hm,ht,hsel,hy⟩
  rcases shape with pure|split
  · exact .inl pure
  · obtain ⟨hp,hk,hq,hpa,hpb,hm⟩ := split
    exact .inr ⟨hp,hk,hq,by omega,by omega,hm⟩

#check wholeOK_mem
#check packet34_payments
#check packet34_capacity
#print axioms wholeOK_mem
#print axioms packet34_payments
#print axioms wholeOK_le
#print axioms packet34_capacity
end FAHall2039
