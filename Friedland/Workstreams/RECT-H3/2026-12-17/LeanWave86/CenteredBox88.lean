import Coverage

namespace RectangularH3

/-- Exact arithmetic domain of the centered field. The strict upper
boundary is automatic on this box; no tensor or rank claim is used. -/
theorem centered_shift_iff {a b c : Nat} :
    (Strict a b c ∧ 25 ≤ a ∧ a ≤ 47 ∧ b < 4*a ∧
      L a b+5 ≤ c ∧ c+6 ≤ 2*L a b) ↔
    (25 ≤ a ∧ a ≤ 47 ∧ a ≤ b ∧ b < 4*a ∧
     ∃ t ≤ 226, 5 ≤ t ∧ t+6 ≤ L a b ∧ c=L a b+t) := by
  constructor
  · rintro ⟨h,ha,hA,hb,hc,hC⟩
    refine ⟨ha,hA,h.ordered₁,hb,c-L a b,?_,?_,?_,?_⟩
    all_goals unfold L at *; omega
  · rintro ⟨ha,hA,hab,hb,t,_,ht,hT,rfl⟩
    have hMul : 24*(b-1) ≤ (a-1)*(b-1) :=
      Nat.mul_le_mul_right (b-1) (by omega)
    have hstrict : Strict a b (L a b+t) := by
      refine ⟨by omega,hab,?_,?_⟩
      · unfold L
        omega
      · unfold Upper
        unfold L at *
        omega
    refine ⟨hstrict,ha,hA,hb,by omega,by omega⟩

#print axioms centered_shift_iff
end RectangularH3
