import ActualMaxSupport144

namespace RectangularH3.FortyEight.Mixed
open Matrix Module MvPolynomial Submodule
noncomputable section
variable {a b c : ℕ}

/-- Genuine FORTYEIGHT defect data with maximal conormal support, the
actual signed positive contact profile, and finitely many independent
maximal-Jacobian fibre witnesses joined on the very same principal open. -/
theorem actualMaxSupportProfile144 (h : Strict a b c) (hlong : L a b < c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (hex : ActualFirstWord132 (expected a b c) a b c)
    (n : ℕ)
    (f : Fin n → MvPolynomial (JointVars144 (expected a b c) a b c) ℂ)
    (hf : ∀ i, ∃ (z : Marks (expected a b c) a b c → ℂ) (v : TensorIndex a b c → ℂ),
      MaxJac144 (expected a b c) z ∧ IsConormal133 z v ∧ eval (Sum.elim z v) (f i) ≠ 0) :
    ∃ (W : Word133 (expected a b c) a b c) (T : ConormalWord133 (expected a b c) a b c)
      (p m w j : ℕ), 0 < m ∧ m+w+j+2 = a+b ∧
      (∀ (z : Marks (expected a b c) a b c → ℂ) (v : TensorIndex a b c → ℂ),
        MaxJac144 (expected a b c) z → IsConormal133 z v → (supportMatrix144 v).rank ≤ p) ∧
      WordEquivariant133 W ∧ WordInKernel133 W ∧ FirstWitness133 W ∧
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      Contact.Generic (fun z => MaxJac144 (expected a b c) z ∧ (eval z ∘ T) ≠ 0 ∧
        (supportMatrix144 (eval z ∘ T)).rank = p ∧
        (∀ i, eval (Sum.elim z (eval z ∘ T)) (f i) ≠ 0) ∧ ContactWordPoint133 W z ∧
        ∀ i, finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = m ∧
          (pairD z (eval z ∘ T) i).rank = w ∧
          finrank ℂ (LinearMap.range (restrictedPairHessian143 z (eval z ∘ T) i)) = j) := by
  obtain ⟨W,hW,hK,hfirst⟩ := hex
  obtain ⟨T,p,hp,hTs,hT,hG⟩ := actualMaxSupport144 h hfail n f hf
  obtain ⟨m,w,j,hs,hc⟩ := actualContactUniform143 h hlong T hT hTs
  have hG' := (hG.and (simultaneous_contact_word_open133 h W hW hK hfirst)).and hc
  have hr := strict_long_second_axis_room133 h hlong
  have hb := h.ordered₁
  have ha := h.first
  let i : Fin (expected a b c) := ⟨0,by omega⟩
  obtain ⟨z,⟨⟨_,hwz⟩,hz⟩⟩ := hG'.nonempty
  have hm : 0 < m := by
    obtain ⟨hmem,hne⟩ := hwz.2 (eval z ∘ T) (hT z) i
    by_contra! h0
    have hzero : finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = 0 := by
      rw [(hz i).1]
      omega
    rw [Submodule.finrank_eq_zero.mp hzero] at hmem
    exact hne hmem
  refine ⟨W,T,p,m,w,j,hm,hs,hp,hW,hK,hfirst,hTs,hT,hG'.mono ?_⟩
  rintro x ⟨⟨⟨hx,hn,hsp,hf⟩,hw⟩,hc⟩
  exact ⟨hx,hn,hsp,hf,hw,hc⟩

#print axioms actualMaxSupportProfile144
end
end RectangularH3.FortyEight.Mixed
