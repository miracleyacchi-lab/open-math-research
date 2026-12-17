import ActualPureMixedSample145

namespace RectangularH3.FortyEight.Mixed
open Module Matrix MvPolynomial Set
noncomputable section
variable {a b c : ℕ}

/-- Actual defect data supplies genuine common H, the positive contact
dimension m and pure/mixed samples whenever their scalar gates hold. -/
theorem actualDefectSample145 (h : Strict a b c) (hlong : L a b < c)
    (hfail : ¬ GridSpan a b c (expected a b c))
    (hex : ActualFirstWord132 (expected a b c) a b c) :
    ∃ (W : Word133 (expected a b c) a b c) (T : ConormalWord133 (expected a b c) a b c)
      (p m w j H : ℕ), 0<m ∧ m+w+j+2=a+b ∧ m≤H ∧
      WordEquivariant133 W ∧ WordInKernel133 W ∧ FirstWitness133 W ∧
      (∀ z g, eval (z ∘ markAction a b c g) ∘ T = eval z ∘ T) ∧
      (∀ z, IsConormal133 z (eval z ∘ T)) ∧
      Contact.Generic (fun z => MaxJac144 (expected a b c) z ∧ (eval z ∘ T) ≠ 0 ∧
        (supportMatrix144 (eval z ∘ T)).rank = p ∧
        finrank ℂ (jointProjectedContact133 z (eval z ∘ T)) = H ∧ ContactWordPoint133 W z ∧
        ∀ i, finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = m ∧
          (pairD z (eval z ∘ T) i).rank = w ∧
          finrank ℂ (LinearMap.range (restrictedPairHessian143 z (eval z ∘ T) i)) = j) ∧
      (∀ {q N ρ : ℕ} (f : Fin q ↪ Fin (expected a b c))
        (out : Fin N ↪ Fin (expected a b c)),
        Set.range out = (Set.range f)ᶜ → q ≤ a → q+m ≤ b → 0<ρ → ρ≤N → H+ρ≤q*m →
        Contact.Generic (fun z : Fin (expected a b c) × (Fin a ⊕ Fin b) → ℂ =>
          FullIncidence (expected a b c+H) ρ (((H+ρ)*(a+b-2) : ℕ) : ℝ)
            (fun t j i => z (t,.inr j) * z (t,.inl i)) (fun t i => z (out t,.inl i)))) ∧
      (∀ {q k N ρ : ℕ} (f : Fin q ↪ Fin (expected a b c)) (s : Fin k ↪ Fin (expected a b c))
        (t : Fin (q+k) ↪ Fin (expected a b c)) (out : Fin N ↪ Fin (expected a b c)),
        Set.range t = Set.range f ∪ Set.range s → (∀ i, s i ∉ Set.range f) →
        Set.range out = (Set.range t)ᶜ → q+2 ≤ a → q+2*(k-1) < b → q+m ≤ b →
        0<ρ → ρ≤N → H+ρ≤q*m+k →
        Contact.Generic (fun z : Fin (expected a b c) × (Fin a ⊕ Fin b) → ℂ =>
          FullIncidence (expected a b c+H) ρ (((H+ρ)*(a+b-2) : ℕ) : ℝ)
            (fun t j i => z (t,.inr j) * z (t,.inl i)) (fun t i => z (out t,.inl i)))) := by
  have ha := h.first
  have hb := h.ordered₁
  have hr := strict_long_second_axis_room133 h hlong
  let t : Fin (expected a b c) := ⟨0,by omega⟩
  obtain ⟨W,T,p,m,w,j,_B,hm,hs,hW,hK,hwitness,hTs,hT,_,hG⟩ :=
    actualJointMaxProfile144 h hlong hfail hex t
  have hD : Contact.Generic (fun z => ∀ i, finrank ℂ (ProjectedContact133 z (eval z ∘ T) i) = m) := by
    apply hG.mono
    rintro z ⟨_,_,_,_,_,hp⟩ i
    exact (hp i).1
  have hR := actual_radial_open132 (c := c) (strict_radial_room132 h)
  obtain ⟨H,hH⟩ := actualJointContactDimension145 T ⟨0,by omega⟩ hTs hR hD
  obtain ⟨z,hDz,hHz⟩ := (hD.and hH).nonempty
  have hmH : m ≤ H := by
    rw [← hDz t,← hHz]
    apply Submodule.finrank_mono
    exact le_iSup (ProjectedContact133 z (eval z ∘ T)) t
  refine ⟨W,T,p,m,w,j,H,hm,hs,hmH,hW,hK,hwitness,hTs,hT,(hG.and hH).mono ?_,?_,?_⟩
  · rintro x ⟨⟨hx,hn,hp,_,hw,hprof⟩,hh⟩
    exact ⟨hx,hn,hp,hh,hw,hprof⟩
  · intro q N ρ f out hcov hqa hqb hρ hN hsz
    exact actualPureIncidence145 h hlong T hTs f out hcov hqa hqb hρ hN hsz
      (hD.mono (fun _ hg i => (hg (f i)).ge)) hH
  · intro q k N ρ f s t out ht hsep hcov hqa hkb hqb hρ hN hsz
    exact actualMixedIncidence145 h hlong T hTs hT W hW hK hwitness f s t out ht hsep hcov
      hqa hkb hqb hρ hN hsz (hD.mono (fun _ hg i => (hg (f i)).ge)) hH

#print axioms actualDefectSample145
end
end RectangularH3.FortyEight.Mixed
