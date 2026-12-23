import GaleUniformPeriod2258
namespace RectangularH3.Gale
open scoped BigOperators

private theorem sigma_repack1225 {I : Type*} {S : I → Type*}
    (v : Sigma S) {i : I} (h : v.1 = i) : (⟨i, h ▸ v.2⟩ : Sigma S) = v := by
  cases v
  cases h
  rfl

private noncomputable def placeEntry1225 {q : ℕ} {w k : Fin q→ℕ}
    (M : (t : Fin q)→Fin (k t)→Fin (w t)→ℂ)
    (i : Σ t : Fin q, Fin (k t)) (u : Σ t : Fin q, Fin (w t)) : ℂ :=
  if h : u.1=i.1 then M i.1 i.2 (h ▸ u.2) else 0

/-- Nonuniform periods preserve their literal rows. Each independently
realizable local witness is moved to its selected labels, then the
already-proved common-Gale theorem chooses one actual raw configuration.
This does not require each period to use the same number of Γ rows. -/
theorem grid_of_gale_variable_period1225 {a b c r q : ℕ}
    (w k : Fin q→ℕ) (hw : ∑ t,w t=r) (hk : (∑ t,k t)+c=r)
    (e : ∀ t,Fin (w t)↪Fin r)
    (G : ∀ t,Fin (k t)→Fin (w t)→ℂ)
    (hG : ∀ t,∃ x : Fin r→Fin a→ℂ,∃ y : Fin r→Fin b→ℂ,
      GaleDirect (e t) (G t) x y) :
    GridSpan a b c r := by
  classical
  let S (t : Fin q) := Fin (w t)
  let J (t : Fin q) := Fin (k t)
  have hcS : Fintype.card (Σ t,S t) = Fintype.card (Fin r) := by
    simp only [Fintype.card_sigma,S,Fintype.card_fin,hw]
  let sE : (Σ t,S t) ≃ Fin r := Fintype.equivOfCardEq hcS
  let jE : (Σ t,J t) ≃ Fin (∑ t,k t) := Fintype.equivOfCardEq (by simp [J])
  let embed (t : Fin q) : S t↪Fin r :=
    ⟨fun u=>sE ⟨t,u⟩,fun _ _ h=>by cases sE.injective h; rfl⟩
  let M (i : Σ t,J t) (p : Fin r) : ℂ := placeEntry1225 G i (sE.symm p)
  have hloc (t : Fin q) : ∃ x : Fin r→Fin a→ℂ,∃ y : Fin r→Fin b→ℂ,
      GaleDirect (embed t) (G t) x y := by
    obtain ⟨x,y,h⟩:=hG t
    exact move_gale_witness2258 (e t) (embed t) h
  have hmatch (t : Fin q) (j : J t) (u : S t) : M ⟨t,j⟩ (embed t u)=G t j u := by
    change placeEntry1225 G ⟨t,j⟩ (sE.symm (sE ⟨t,u⟩))=_
    rw [Equiv.symm_apply_apply]
    exact dif_pos rfl
  have hzero (t : Fin q) (j : J t) (p : Fin r)
      (hn : p∉Set.range (embed t)) : M ⟨t,j⟩ p=0 := by
    apply dif_neg
    intro he
    change (sE.symm p).1=t at he
    apply hn
    refine ⟨he ▸ (sE.symm p).2,?_⟩
    change sE ⟨t,he ▸ (sE.symm p).2⟩=p
    rw [sigma_repack1225 _ he,Equiv.apply_symm_apply]
  have hcov (p : Fin r) : ∃ t,p∈Set.range (embed t) := by
    obtain ⟨⟨t,u⟩,hu⟩:=sE.surjective p
    exact ⟨t,u,hu⟩
  obtain ⟨x,y,hxy⟩:=common_gale_blocks embed G M hloc hmatch hzero hcov
  let Γ : Matrix (Fin (∑ t,k t)) (Fin r) ℂ := fun i p=>M (jE.symm i) p
  refine grid_of_gale1920 hk x y Γ ?_
  intro F hF hsum
  apply hxy F hF
  intro i b a
  simpa only [Γ,Equiv.symm_apply_apply] using hsum (jE i) b a

#print axioms grid_of_gale_variable_period1225
end RectangularH3.Gale
