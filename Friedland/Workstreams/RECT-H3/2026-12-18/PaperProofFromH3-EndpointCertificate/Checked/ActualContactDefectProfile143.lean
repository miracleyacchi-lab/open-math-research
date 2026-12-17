import ActualContactUniform143

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {a b c : ℕ}

/-- Genuine stationary-Fourier defect input gives one polynomial word, one
polynomial conormal, and a signed contact profile on their same open. -/
theorem actualContactDefectProfile143 (h : Strict a b c) (hlong : L a b < c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (hex : ActualFirstWord132 (expected a b c) a b c) :
    ∃ (W : Word133 (expected a b c) a b c) (T : ConormalWord133 (expected a b c) a b c)
      (m w j : ℕ), 0 < m ∧ m+w+j+2 = a+b ∧
      WordEquivariant133 W ∧ WordInKernel133 W ∧ FirstWitness133 W ∧
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      Contact.Generic (fun z => (eval z ∘ T) ≠ 0 ∧ ContactWordPoint133 W z ∧
        ∀ i, finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = m ∧
          (pairD z (eval z ∘ T) i).rank = w ∧
          finrank ℂ (LinearMap.range (restrictedPairHessian143 z (eval z ∘ T) i)) = j) := by
  obtain ⟨W,T,hW,hK,hTs,hT,hc⟩ := strict_common_conormal_contact133 h hfail hex
  obtain ⟨m,w,j,hs,hc'⟩ := actualContactUniform143 h hlong T hT hTs
  have hG := hc.and hc'
  have hr := strict_long_second_axis_room133 h hlong
  have hb := h.ordered₁
  have ha := h.first
  let i : Fin (expected a b c) := ⟨0,by omega⟩
  obtain ⟨z,⟨⟨_,hp⟩,hz⟩⟩ := hG.nonempty
  have hrank : 0 < m := by
    obtain ⟨hm,hne⟩ := hp.2 (eval z ∘ T) (hT z) i
    by_contra! h0
    have hzero : finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = 0 := by
      rw [(hz i).1]
      omega
    rw [Submodule.finrank_eq_zero.mp hzero] at hm
    exact hne (show _ = 0 from hm)
  refine ⟨W,T,m,w,j,hrank,hs,hW,hK,⟨z,i,hp.1 i⟩,hTs,hT,?_⟩
  exact hG.mono (fun _ hh => ⟨hh.1.1,hh.1.2,hh.2⟩)

#print axioms actualContactDefectProfile143
end
end RectangularH3.FortyEight.Mixed
