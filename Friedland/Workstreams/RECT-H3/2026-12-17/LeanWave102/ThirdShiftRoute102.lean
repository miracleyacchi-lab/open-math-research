import ThirdConsecutivePackets102

namespace RectangularH3.EarlyTransport46
variable {I J : Type} [DecidableEq J]

def thirdShiftQuota102 (ρ : I ≃ I) (M : I → Nat) (d : I → J) (j : J) (g : I) : Nat :=
  if d (ρ.symm g)=j then M (ρ.symm g) else 0

private theorem shift_class102 (ρ : I ≃ I) (M : I → Nat) (d : I → J) (j : J)
    (x : Σ g, Fin (thirdShiftQuota102 ρ M d j g)) : d (ρ.symm x.1) = j := by
  have hh := x.2.isLt
  by_contra hn
  simp [thirdShiftQuota102,hn] at hh

/-- The unique receiver for a donor is its image under the fixed permutation.
Receivers in all other classes have an empty original-label fibre. -/
def thirdShiftRoute102 (ρ : I ≃ I) (M : I → Nat) (d : I → J) (j : J) :
    (Σ g, Fin (thirdShiftQuota102 ρ M d j g)) ≃ (Σ i : {i // d i=j}, Fin (M i.val)) where
  toFun x :=
    ⟨⟨ρ.symm x.1, shift_class102 ρ M d j x⟩,
     ⟨x.2.val, by simpa [thirdShiftQuota102,shift_class102 ρ M d j x] using x.2.isLt⟩⟩
  invFun x :=
    ⟨ρ x.1.val, ⟨x.2.val,by simp [thirdShiftQuota102,x.1.property]⟩⟩
  left_inv := by
    rintro ⟨g,k⟩
    apply Sigma.ext
    · exact ρ.apply_symm_apply g
    · exact (Fin.heq_ext_iff (congrArg (thirdShiftQuota102 ρ M d j) (ρ.apply_symm_apply g))).2 rfl
  right_inv := by
    rintro ⟨i,k⟩
    apply Sigma.ext
    · apply Subtype.ext
      exact ρ.symm_apply_apply i.val
    · exact (Fin.heq_ext_iff (congrArg M (ρ.symm_apply_apply i.val))).2 rfl

theorem third_shift_source102 (ρ : I ≃ I) (M : I → Nat) (d : I → J) (j : J)
    (x : Σ g, Fin (thirdShiftQuota102 ρ M d j g)) :
    (thirdShiftRoute102 ρ M d j x).1.val = ρ.symm x.1 := rfl

theorem third_shift_dest102 (ρ : I ≃ I) (M : I → Nat) (d : I → J) (j : J)
    (x : Σ i : {i // d i=j}, Fin (M i.val)) :
    ((thirdShiftRoute102 ρ M d j).symm x).1 = ρ x.1.val ∧
    ((thirdShiftRoute102 ρ M d j).symm x).2.val = x.2.val := ⟨rfl,rfl⟩

#print axioms thirdShiftRoute102
end RectangularH3.EarlyTransport46
