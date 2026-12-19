import ContactColumns

/-! Reindex a literal quotient certificate without choosing new
rank-one products. Both the source rows and marked prefix share
the same second-factor equivalence. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix
variable {U V Q : Type*} [Fintype U] [Fintype V] [Fintype Q]
variable {p B E h : ℕ}

theorem fan_reindex_surj262 {A B A' B' : Type*} [Fintype B] [Fintype B']
    (M : Matrix A B ℂ) (ha : A' ≃ A) (hb : B' ≃ B)
    (hm : Function.Surjective M.mulVec) :
    Function.Surjective (M.submatrix ha hb).mulVec := by
  intro y
  obtain ⟨v,hv⟩ := hm (y ∘ ha.symm)
  refine ⟨v ∘ hb,?_⟩
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (v ∘ hb) ∘ hb.symm = v := by funext j; simp [Function.comp_def]
  rw [he,hv]
  funext i
  simp [Function.comp_def]

def fanSource262 {p : ℕ} (x : V → Fin p → ℂ) (y : V → U → ℂ) :
    Matrix (Fin p × U) V ℂ :=
  fun ij t => x t ij.1*y t ij.2

def fanPrefixMatrix262 (M : Matrix Q (Fin p × U) ℂ) (incl : Fin h ↪ Fin p) :
    Matrix Q (Fin h × U) ℂ :=
  fun d j => M d (incl j.1,j.2)

omit [Fintype V] [Fintype Q] in
theorem fan_reindex_certificate262
    (M : Matrix Q (Fin p × U) ℂ)
    (x : V → Fin p → ℂ) (y : V → U → ℂ)
    (w : Fin B ≃ U) (l : Fin (p*B-E) ≃ V) (incl : Fin h ↪ Fin p)
    (ha : M * fanSource262 x y = 0)
    (hr : Function.Surjective (fanSource262 x y)ᵀ.mulVec)
    (hs : Function.Surjective (fanPrefixMatrix262 M incl).mulVec) :
    let N := M.submatrix id (Equiv.prodCongr (Equiv.refl (Fin p)) w)
    let X := x ∘ l
    let Y := fun t j => y (l t) (w j)
    N * fanSource262 X Y = 0 ∧
      Function.Surjective (fanSource262 X Y)ᵀ.mulVec ∧
      Function.Surjective (fanPrefixMatrix262 N incl).mulVec := by
  let P := Equiv.prodCongr (Equiv.refl (Fin p)) w
  let A := fanSource262 x y
  have hA : fanSource262 (x ∘ l) (fun t j => y (l t) (w j)) = A.submatrix P l := rfl
  dsimp only
  rw [hA]
  refine ⟨?_,?_,?_⟩
  · change M.submatrix id P * A.submatrix P l = 0
    rw [Matrix.submatrix_mul_equiv,ha,Matrix.submatrix_zero]
    rfl
  · rw [Matrix.transpose_submatrix]
    exact fan_reindex_surj262 Aᵀ l P hr
  · exact fan_reindex_surj262 (fanPrefixMatrix262 M incl) (Equiv.refl Q)
      (Equiv.prodCongr (Equiv.refl (Fin h)) w) hs

#print axioms fan_reindex_certificate262
end RectangularH3.FortyEight.SmallWide
