import FiveCorePhysicalBlockRestriction

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G]
variable {a b H R : ℕ} {n r h : G → ℕ}

omit [Fintype G] in
theorem groupVector_single {s : G} (j : Fin (n s)) :
    groupVector s (Pi.single j 1 : Fin (n s) → ℂ) =
      (Pi.single (⟨s,j⟩ : Σ t, Fin (n t)) 1 : (Σ t, Fin (n t)) → ℂ) := by
  classical
  funext i
  rcases i with ⟨t,k⟩
  by_cases e : t=s
  · subst t
    simp [Pi.single_apply]
  · rw [groupVector_other e]
    have hn : (⟨t,k⟩ : Σ t, Fin (n t)) ≠ ⟨s,j⟩ := fun hh => e (congrArg Sigma.fst hh)
    simp [hn]

omit [Fintype G] [DecidableEq G] in
theorem reindex_single {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (j : J) :
    (Pi.single j 1 : J → ℂ) ∘ e = (Pi.single (e.symm j) 1 : I → ℂ) := by
  funext i
  simp only [Function.comp_apply, Pi.single_apply]
  by_cases h : i=e.symm j
  · subst i
    simp
  · have h' : e i ≠ j := fun he => h (e.eq_symm_apply.mpr he)
    simp [h,h']

omit [Fintype G] [DecidableEq G] in
theorem reindex_dot_matvec {I J I' J' : Type*}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (P : Matrix I J ℂ) (er : I' ≃ I) (ec : J' ≃ J) (β : I → ℂ) (v : J → ℂ) :
    (β ∘ er) ⬝ᵥ (P.submatrix er ec *ᵥ (v ∘ ec)) = β ⬝ᵥ (P *ᵥ v) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have h : (v ∘ ec) ∘ ec.symm = v := by funext j; exact congrArg v (ec.apply_symm_apply j)
  rw [h,comp_equiv_dotProduct_comp_equiv]

/-- Physically partitioned original F and original radial records,
transported to the Fin dimensions used by the original differential
criterion. The displayed equivalences are the actual column, radial
label, and quotient partitions, not basis changes. -/
theorem original_tests_of_shared_physical_blocks
    (x : ∀ s, Fin (r s) → Fin a → ℂ) (y : ∀ s, Fin (r s) → Fin (n s) → ℂ)
    (F : ∀ s, Matrix (Fin (h s)) (Fin a × Fin (n s)) ℂ)
    (selected : Fin a → Prop)
    (eB : Fin b ≃ Σ s, Fin (n s)) (eH : Fin H ≃ Σ s, Fin (h s))
    (eR : Fin R ≃ Σ s, Fin (r s))
    (tests : ∀ s t β, PhysicalPairChecks x y F selected s t β → β = 0) :
    let X := fun v : Fin R => x (eR v).1 (eR v).2
    let Y := fun v : Fin R => groupVector (eR v).1 (y (eR v).1 (eR v).2) ∘ eB
    let P := (physicalBlockQuotient F).submatrix eH ((Equiv.refl (Fin a)).prodCongr eB)
    ∀ β : Matrix (Fin R) (Fin H) ℂ,
      (∀ s i, β.row s ⬝ᵥ (P *ᵥ (fun j : Fin a × Fin b =>
        (Pi.single i 1 : Fin a → ℂ) j.1*Y s j.2)) = 0) →
      (∀ s j, β.row s ⬝ᵥ (P *ᵥ (fun i : Fin a × Fin b =>
        X s i.1*(Pi.single j 1 : Fin b → ℂ) i.2)) = 0) →
      (∀ i, ¬selected i → ∀ j k, (∑ s, X s i*Y s j*β s k)=0) →
      (∀ i, selected i → ∀ j l,
        (∑ s, X s i*Y s j*(∑ k, β s k * P k (i,l)))=0) →
      β = 0 := by
  dsimp only
  let X := fun v : Fin R => x (eR v).1 (eR v).2
  let Y := fun v : Fin R => groupVector (eR v).1 (y (eR v).1 (eR v).2) ∘ eB
  let ep := (Equiv.refl (Fin a)).prodCongr eB
  let P := (physicalBlockQuotient F).submatrix eH ep
  intro β hX hY hOff hOn
  let βg : Matrix (Σ s,Fin (r s)) (Σ s,Fin (h s)) ℂ := β.submatrix eR.symm eH.symm
  have hβ (v : Σ s, Fin (r s)) : βg.row v ∘ eH = β.row (eR.symm v) := by
    funext k
    simp [βg, Matrix.row]
  have hYg (v : Σ s,Fin (r s)) (t : G) (j : Fin (n t)) :
      βg.row v ⬝ᵥ (physicalBlockQuotient F *ᵥ (fun i : Fin a × (Σ s,Fin (n s)) =>
        x v.1 v.2 i.1 * groupVector t (Pi.single j 1 : Fin (n t) → ℂ) i.2)) = 0 := by
    rw [← reindex_dot_matvec _ eH ep, hβ]
    have hvec :
      (fun i : Fin a × (Σ s,Fin (n s)) =>
        x v.1 v.2 i.1 * groupVector t (Pi.single j 1 : Fin (n t) → ℂ) i.2) ∘ ep =
      (fun i : Fin a × Fin b => X (eR.symm v) i.1 *
        (Pi.single (eB.symm ⟨t,j⟩) 1 : Fin b → ℂ) i.2) := by
      funext i
      have h := congrFun (reindex_single eB ⟨t,j⟩) i.2
      change x v.1 v.2 i.1 * groupVector t (Pi.single j 1) (eB i.2) = _
      rw [groupVector_single]
      change (Pi.single (⟨t,j⟩ : Σ s, Fin (n s)) 1 : (Σ s,Fin (n s)) → ℂ) (eB i.2) =
        _ at h
      rw [h]
      dsimp only [X]
      rw [eR.apply_symm_apply]
    rw [hvec]
    exact hY (eR.symm v) (eB.symm ⟨t,j⟩)
  have hXg (v : Σ s,Fin (r s)) (i : Fin a) :
      βg.row v ⬝ᵥ (physicalBlockQuotient F *ᵥ (fun j : Fin a × (Σ s,Fin (n s)) =>
        (Pi.single i 1 : Fin a → ℂ) j.1 * groupVector v.1 (y v.1 v.2) j.2)) = 0 := by
    rw [← reindex_dot_matvec _ eH ep,hβ]
    have hvec :
      (fun j : Fin a × (Σ s,Fin (n s)) =>
        (Pi.single i 1 : Fin a → ℂ) j.1 * groupVector v.1 (y v.1 v.2) j.2) ∘ ep =
      (fun j : Fin a × Fin b => (Pi.single i 1 : Fin a → ℂ) j.1 *
        Y (eR.symm v) j.2) := by
      funext j
      change (Pi.single i 1 : Fin a → ℂ) j.1 * groupVector v.1 (y v.1 v.2) (eB j.2) =
        (Pi.single i 1 : Fin a → ℂ) j.1 *
          groupVector (eR (eR.symm v)).1 (y (eR (eR.symm v)).1 (eR (eR.symm v)).2) (eB j.2)
      rw [eR.apply_symm_apply]
    rw [hvec]
    exact hX (eR.symm v) i
  have hOffg (i : Fin a) (hi : ¬selected i) (j : Σ s,Fin (n s)) (k : Σ s,Fin (h s)) :
      (∑ v : (Σ s,Fin (r s)), x v.1 v.2 i*groupVector v.1 (y v.1 v.2) j*βg v k)=0 := by
    rw [← eR.sum_comp]
    simpa [X,Y,βg,Function.comp_def] using hOff i hi (eB.symm j) (eH.symm k)
  have hOng (i : Fin a) (hi : selected i) (j l : Σ s,Fin (n s)) :
      (∑ v : (Σ s,Fin (r s)), x v.1 v.2 i*groupVector v.1 (y v.1 v.2) j*
        (∑ k, βg v k * physicalBlockQuotient F k (i,l)))=0 := by
    rw [← eR.sum_comp]
    simp_rw [← eH.sum_comp]
    simpa [X,Y,βg,ep,Function.comp_def] using hOn i hi (eB.symm j) (eB.symm l)
  have hPair := original_block_pair_readback x y F selected βg hYg hXg hOffg hOng
  have hZero := physical_blocks_cotangent_zero x y F selected tests βg hPair
  apply Matrix.ext
  intro i j
  have H := congrFun (congrFun hZero (eR i)) (eH j)
  simpa [βg] using H

#print axioms original_tests_of_shared_physical_blocks
end RectangularH3.FiveCorePoles.Cotangent
