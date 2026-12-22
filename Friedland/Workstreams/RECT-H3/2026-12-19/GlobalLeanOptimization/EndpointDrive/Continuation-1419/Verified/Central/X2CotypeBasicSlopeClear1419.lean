import X2OwnerCofactorAction1328

namespace RectangularH3.X2
open scoped BigOperators
variable {K B T : Type*} [CommRing K] [Fintype B] [DecidableEq B]

def cotypeBasicDelta1419 (s : B → K) (anchor : K) : K :=
  ∏ i, (s i - anchor)

/-- Fraction-free star slope on exactly the basic roster. Extras receive
the scalar Δ (identity before clearing) and never introduce a star pole. -/
def cotypeBasicCleared1419 (s : B → K) (anchor : K) : B ⊕ T → K :=
  Sum.elim (fun i => ∏ j ∈ Finset.univ.erase i, (s j-anchor))
    (fun _ => cotypeBasicDelta1419 s anchor)

variable {F : Type*} [Field F]

theorem x2_cotype_basic_cleared_exact1419 (s : B → F) (a : F)
    (h : ∀ i, s i ≠ a) :
    cotypeBasicDelta1419 s a ≠ 0 ∧
    ∀ i : B ⊕ T, cotypeBasicCleared1419 s a i =
      cotypeBasicDelta1419 s a * Sum.elim (fun j => (s j-a)⁻¹) (fun _ => 1) i := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (h i)),?_⟩
  rintro (i|i)
  · change (∏ j ∈ Finset.univ.erase i, (s j - a)) = cotypeBasicDelta1419 s a * (s i - a)⁻¹
    unfold cotypeBasicDelta1419
    rw [← Finset.prod_erase_mul Finset.univ (fun j => s j - a) (Finset.mem_univ i),
      mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr (h i)),mul_one]
  · exact (mul_one _).symm

/-- The polynomial cleared diagonal and its denominator transform together
under the original basic-label action, leaving all extra labels unchanged. -/
theorem x2_cotype_basic_cleared_action1419 (s : B → F) (a : F)
    (h : ∀ i, s i ≠ a) (π : Equiv.Perm B) :
    cotypeBasicCleared1419 (s ∘ π.symm) a =
      cotypeBasicCleared1419 s a ∘ (Equiv.sumCongr π (Equiv.refl T)).symm := by
  have hd : cotypeBasicDelta1419 (s ∘ π.symm) a = cotypeBasicDelta1419 s a :=
    π.symm.prod_comp (fun j => s j - a)
  funext i
  rw [show (cotypeBasicCleared1419 s a ∘ (Equiv.sumCongr π (Equiv.refl T)).symm) i =
    cotypeBasicCleared1419 s a ((Equiv.sumCongr π (Equiv.refl T)).symm i) from rfl]
  rw [(x2_cotype_basic_cleared_exact1419 (T:=T) (s ∘ π.symm) a (fun j => h (π.symm j))).2 i,
    (x2_cotype_basic_cleared_exact1419 (T:=T) s a h).2,hd]
  rcases i with (i|i) <;> rfl

#print axioms x2_cotype_basic_cleared_exact1419
#print axioms x2_cotype_basic_cleared_action1419
end RectangularH3.X2
