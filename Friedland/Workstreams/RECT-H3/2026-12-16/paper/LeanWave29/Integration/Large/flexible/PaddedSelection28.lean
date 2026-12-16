import PlaneInterface28

/-! Retain fewer than all lifted directions. Compute the cost w from
    the full contact group before selecting the retained subset. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r H ρ P w N n q₀ a₀ : ℕ} {I : Type*} [Fintype I] {scale Kmax : ℝ}

omit [Fintype I] in
theorem retained_point28 (out : Fin N ↪ Fin r) (t : Fin (H+P) → Fin r)
    (e : Fin (H+ρ) ↪ Fin (H+P))
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (hg : Contact.Generic (PointContacts28 H P out t F)) :
    Contact.Generic (PointContacts28 H ρ out (t ∘ e) F) := by
  apply hg.mono
  rintro x ⟨hd,hr,Y,hy,hi⟩
  exact ⟨hd,hr,Y ∘ e,fun i => hy (e i),hi.comp e e.injective⟩

theorem no_padded28 (hs : Strict a b c) (hρ : 0 < ρ)
    (out : Fin N ↪ Fin (expected a b c)) (t : Fin (H+P) → Fin (expected a b c))
    (ht : ∀ l, t l ∉ Set.range out) (he : ρ ≤ P)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 (expected a b c) a b) ℂ)
    (hsym : StableSpace28 out F)
    (hw : ∀ l, a+b ≤ w + Fintype.card {j // t j = t l} + 2)
    (hq : q₀ ≤ deficit a b c / b) (ha : a₀ ≤ a)
    (hscale : 0 < scale) (hk : 0 ≤ Kmax) (hB : 0 < B (n+1) q₀ a₀)
    (hkq : ∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax)
    (htest : PointTest n b q₀ a₀ H N ρ scale Kmax ((H+ρ)*w : ℕ)) :
    ¬ Contact.Generic (PointContacts28 H P out t F) := by
  intro hg
  have hr := (expected_pos_lt_product hs).2.le
  let e : Fin (H+ρ) ↪ Fin (H+P) := Fin.castLEEmb (by omega)
  let l := t ∘ e
  obtain ⟨u,v,hstable,ho⟩ := arbitrary_lifts28 hr out l (fun i => ht (e i))
    F hsym (retained_point28 out t e F hg)
  have hR (i) : sectionEq28 F (radialSection28 a b i) := by
    apply section_generic28 _ _
    apply ho.mono
    intro z hz
    rw [radial_value28]
    exact hz.2.1 i
  have hX (i) : sectionEq28 F (liftSection28 (l i) (u i) (v i)) :=
    section_generic28 _ _ (ho.mono (fun _ h => h.2.2.1 i))
  apply no_sections28 hs hρ out l (fun i => ht (e i)) u v F hR hX hq ha hscale hk hB hkq htest
  apply (((ho.and hg).and (radial_independent28 hr)).and
    (lift_symmetry28 (ρ := ρ) out _ hstable)).mono
  rintro z ⟨⟨⟨⟨hd,_,_,hi⟩,⟨_,hR',Y,hY,hY'⟩⟩,hli⟩,hu⟩
  refine ⟨hd,hi,?_,hu⟩
  intro i
  let S := LinearMap.ker (sectionMap28 z F)
  have hQ : Radial25 z (l i) ∈ selectedRadials28 out z :=
    Submodule.subset_span ⟨l i,ht (e i),rfl⟩
  have h := selected_cost28 z S _ t Y hY' hY (t (e i)) (hR' _) hQ (hli.ne_zero _)
  have h' := hw (e i)
  change finrank ℂ ((LinearMap.range (pairMap28 z (t (e i)))).map S.mkQ) ≤ w
  omega

#print axioms retained_point28
#print axioms no_padded28
end
end RectangularH3.FortyEight
