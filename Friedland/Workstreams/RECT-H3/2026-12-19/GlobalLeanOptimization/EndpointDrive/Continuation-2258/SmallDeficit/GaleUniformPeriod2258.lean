import GalePeriodTransport2258
import PaperGaleCompleteRows1920

namespace RectangularH3.Gale
open scoped BigOperators

private theorem sigma_repack2258 {I : Type*} {S : I → Type*}
    (v : Sigma S) {i : I} (h : v.1 = i) :
    (⟨i, h ▸ v.2⟩ : Sigma S) = v := by
  cases v
  cases h
  rfl

private noncomputable def placeEntry2258 {q k : ℕ} {w : Fin q → ℕ}
    (M : (t : Fin q) → Fin k → Fin (w t) → ℂ)
    (i : Fin q × Fin k) (u : Σ t : Fin q, Fin (w t)) : ℂ :=
  if h : u.1 = i.1 then M i.1 i.2 (h ▸ u.2) else 0

/-- One actual n-label Gale test with k equations suffices for any
partition of the full labels into q periods of size at most n, if q*k
leaves exactly c third directions.  A shortened period keeps the
same k equations.  Constituent witnesses move by permutations, and
the resulting block tests are imposed on one common pair point. -/
theorem grid_of_gale_uniform_period2258 {a b c r n k q : ℕ}
    (hdim : q*k+c=r)
    (w : Fin q → ℕ) (hw : ∑ t, w t = r) (hle : ∀ t, w t ≤ n)
    (e : Fin n ↪ Fin r)
    (x₀ : Fin r → Fin a → ℂ) (y₀ : Fin r → Fin b → ℂ)
    (G : Matrix (Fin k) (Fin n) ℂ)
    (hG : GaleDirect e G x₀ y₀) : GridSpan a b c r := by
  let S (t : Fin q) := Fin (w t)
  let J (_ : Fin q) := Fin k
  have hcS : Fintype.card (Σ t, S t) = Fintype.card (Fin r) := by
    simp only [Fintype.card_sigma, S, Fintype.card_fin, hw]
  let sE : (Σ t, S t) ≃ Fin r := Fintype.equivOfCardEq hcS
  let jE : (Σ t, J t) ≃ Fin (q*k) := Fintype.equivOfCardEq (by simp [J])
  let embed (t : Fin q) : S t ↪ Fin r :=
    ⟨fun u => sE ⟨t,u⟩, fun _ _ h => by cases sE.injective h; rfl⟩
  let restrict (t : Fin q) : S t ↪ Fin n :=
    ⟨Fin.castLE (hle t), fun _ _ h => Fin.ext (congrArg (fun i : Fin n => i.val) h)⟩
  let minor (t : Fin q) (j : J t) (u : S t) : ℂ := G j (restrict t u)
  let M (i : Σ t, J t) (p : Fin r) : ℂ := placeEntry2258 minor (i.1,i.2) (sE.symm p)
  have hloc (t : Fin q) :
      ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
        GaleDirect (embed t) (minor t) x y :=
    move_gale_witness2258 ((restrict t).trans e) (embed t) (gale_subset2258 hG (restrict t))
  have hmatch (t : Fin q) (j : J t) (u : S t) : M ⟨t,j⟩ (embed t u) = minor t j u := by
    change placeEntry2258 minor (t,j) (sE.symm (sE ⟨t,u⟩)) = _
    rw [Equiv.symm_apply_apply]
    exact dif_pos rfl
  have hzero (t : Fin q) (j : J t) (p : Fin r)
      (hn : p ∉ Set.range (embed t)) : M ⟨t,j⟩ p = 0 := by
    apply dif_neg
    intro he
    change (sE.symm p).1 = t at he
    apply hn
    refine ⟨he ▸ (sE.symm p).2, ?_⟩
    change sE ⟨t,he ▸ (sE.symm p).2⟩ = p
    rw [sigma_repack2258 _ he, Equiv.apply_symm_apply]
  have hcov (p : Fin r) : ∃ t, p ∈ Set.range (embed t) := by
    obtain ⟨⟨t,u⟩,hu⟩ := sE.surjective p
    exact ⟨t,u,hu⟩
  obtain ⟨x,y,hxy⟩ := common_gale_blocks embed minor M hloc hmatch hzero hcov
  let Γ : Matrix (Fin (q*k)) (Fin r) ℂ := fun i p => M (jE.symm i) p
  refine grid_of_gale1920 hdim x y Γ ?_
  intro F hF hsum
  apply hxy F hF
  intro i b a
  simpa only [Γ, Equiv.symm_apply_apply] using hsum (jE i) b a

#print axioms grid_of_gale_uniform_period2258
end RectangularH3.Gale
