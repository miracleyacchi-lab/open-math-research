import OwnerFrame27
import CutFrame27
import ChartEvaluation27
import FortyEightActualExit
import FortyEightOwnerLabels

/-! Uniform rank after correlated cuts inside actual owner annihilators.
    All positions evaluate on the same rows and the same field extension. -/
namespace RectangularH3.FortyEight
open Module Matrix Set
open scoped Matrix
variable {K I : Type*} [CommRing K] [Algebra K ℂ] [Fintype I] {n a : ℕ}

theorem owner_cut_loss27 (p : Fin n → ℕ) (A : ∀ t, Matrix (Fin (p t)) (Fin a) K)
    (hdet : ∀ t, ((A t).map (algebraMap K ℂ) * ((A t).map (algebraMap K ℂ))ᵀ).det ≠ 0)
    (C : Fin n → Submodule ℂ (Dual ℂ (Fin a → ℂ)))
    (hsub : ∀ t, C t ≤ ownerPlane ((A t).map (algebraMap K ℂ)))
    (z : I → Fin a → ℂ) (hz : AlgebraicIndependent K (fun u : I × Fin a => z u.1 u.2)) :
    min (finrank ℂ (productSpace C))
      (Fintype.card I - ∑ t, (finrank ℂ (ownerPlane ((A t).map (algebraMap K ℂ))) -
        finrank ℂ (C t)) * finrank ℂ (C t)) ≤
      finrank ℂ ((productSpace C).map (evaluationOn27 z)) := by
  classical
  let q := fun t => finrank ℂ (ownerPlane ((A t).map (algebraMap K ℂ)))
  let l := fun t => finrank ℂ (C t)
  choose f hli hs using fun t => owner_frame27 (K := K) (E := ℂ) (A t) (hdet t)
  let g := fun t j => asForm (algebraMap K ℂ ∘ f t j)
  have hg (t : Fin n) : C t ≤ Submodule.span ℂ (range (g t)) := (hsub t).trans (hs t).le
  choose τ Y hy hc using fun t => cut_frame27 (g t) (hli t) (C t) (hg t) (rfl : finrank ℂ (C t) = l t)
  exact chart_kernel27 (K := K) (E := ℂ) (I := I) q l τ Y hy f C hc z hz

#print axioms owner_cut_loss27
end RectangularH3.FortyEight

/-! The actual support restriction is embedded into the *one* original
    list of first marks. The complement of this embedding contains every
    owner of every selected column. Thus those owners can be put into the
    common base, paying only the Grassmannian dimensions of the cuts. -/
namespace RectangularH3.FortyEight
open Module Matrix Set
open scoped Matrix
variable {K : Type*} [CommRing K] [Algebra K ℂ] {n a b r N : ℕ}

theorem actual_loss27 (p : Fin b → ℕ) (e : OwnerLabels p ≃ Fin r)
    (x : Fin r × Fin a → ℂ) (hx : AlgebraicIndependent K x)
    (hd : ∀ j, let A := actualOwners p e.toEmbedding x j; (A * Aᵀ).det ≠ 0)
    (C : Fin b → Submodule ℂ (Dual ℂ (Fin a → ℂ)))
    (hs : ∀ j, C j ≤ ownerPlane (actualOwners p e.toEmbedding x j))
    (out : Fin N ↪ Fin r) (t : Fin n ↪ Fin b)
    (s : Finset (Fin N)) (ho : ∀ i ∈ s, (e.symm (out i)).1 ∉ Finset.univ.map t) :
    min (finrank ℂ (productSpace (fun i => C (t i))))
       (s.card - ∑ i, (finrank ℂ (ownerPlane (actualOwners p e.toEmbedding x (t i))) -
         finrank ℂ (C (t i))) * finrank ℂ (C (t i))) ≤
      finrank ℂ ((productSpace (fun i => C (t i))).map (evalSet (fun i l => x (out i,l)) s)) := by
  classical
  let U : Set (Fin r) := {u | (e.symm u).1 ∈ Finset.univ.map t}
  let Q := Algebra.adjoin K (range fun v : U × Fin a => x (v.1.val,v.2))
  let A (i : Fin n) : Matrix (Fin (p (t i))) (Fin a) Q :=
    Matrix.of fun j k => ⟨x (e ⟨t i,j⟩,k),
      Algebra.subset_adjoin ⟨(⟨e ⟨t i,j⟩,by
        change (e.symm (e ⟨t i,j⟩)).1 ∈ Finset.univ.map t
        rw [Equiv.symm_apply_apply]
        exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,k),rfl⟩⟩
  let z (i : s) (k : Fin a) := x (out i.val,k)
  let u : s × Fin a → ↥(Uᶜ) × Fin a := fun v => (⟨out v.1.val, ho _ v.1.property⟩,v.2)
  have hi : Function.Injective u := by
    intro i j he
    exact Prod.ext (Subtype.ext (out.injective
      (congrArg (fun v : ↥(Uᶜ) × Fin a => v.1.val) he))) (congrArg (fun v : ↥(Uᶜ) × Fin a => v.2) he)
  have hz : AlgebraicIndependent Q (fun v : s × Fin a => z v.1 v.2) :=
    (basis_shift27 (K := K) U (fun i k => x (i,k)) hx).comp u hi
  have h := owner_cut_loss27 (K := Q) (I := ↥s) (p ∘ t) A
    (fun i => hd (t i)) (fun i => C (t i)) (fun i => hs (t i)) z hz
  rw [Fintype.card_coe] at h
  exact h

#print axioms actual_loss27
end RectangularH3.FortyEight

/-! Direct interface to BalancedExit, uniformly in the second cut. -/
namespace RectangularH3.FortyEight
open Module Matrix
open scoped Matrix
variable {K : Type*} [CommRing K] [Algebra K ℂ] {n a b r N : ℕ}

theorem outside_uniform27 (p : Fin b → ℕ) (e : OwnerLabels p ≃ Fin r)
    (x : Fin r × Fin a → ℂ) (hx : AlgebraicIndependent K x)
    (hd : ∀ j, let A := actualOwners p e.toEmbedding x j; (A * Aᵀ).det ≠ 0)
    (C : Fin b → Submodule ℂ (Dual ℂ (Fin a → ℂ)))
    (out : Fin N ↪ Fin r) (Kmax : ℝ)
    (hk : ∀ j, (finrank ℂ (ownerPlane (actualOwners p e.toEmbedding x j)) : ℝ) ≤ Kmax) :
    let P := fun j => ownerPlane (actualOwners p e.toEmbedding x j)
    OutsideEvaluation (fun i => (e.symm (out i)).1)
      (fun i l => x (out i,l)) (fun j => P j ⊓ C j) (cutSize P C) Kmax n := by
  let P := fun j => ownerPlane (actualOwners p e.toEmbedding x j)
  let F : Fin b → Submodule ℂ (Dual ℂ (Fin a → ℂ)) := fun j => P j ⊓ C j
  let d := fun j => finrank ℂ (P j) - finrank ℂ (F j)
  intro _ t s h
  have hu := actual_loss27 (K := K) p e x hx hd F (fun _ => inf_le_left) out t s h
  let D := ∑ i, d (t i) * finrank ℂ (F (t i))
  have hD : (D : ℝ) ≤ Kmax * ∑ i, cutSize P C (t i) := by
    rw [Finset.mul_sum]
    unfold D
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [Nat.cast_mul,mul_comm]
    have hle : (finrank ℂ (F (t i)) : ℝ) ≤ Kmax :=
      (Nat.cast_le.mpr (Submodule.finrank_mono (show F (t i) ≤ P (t i) from inf_le_left))).trans
        (hk (t i))
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  have hsub : (s.card : ℝ) - Kmax * ∑ i, cutSize P C (t i) ≤ ((s.card - D : ℕ) : ℝ) := by
    apply (sub_le_sub_left hD _).trans
    rw [sub_le_iff_le_add,← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  apply (min_le_min_left _ hsub).trans
  unfold dimR
  rw [← Nat.cast_min]
  exact Nat.cast_le.mpr hu

#print axioms outside_uniform27
end RectangularH3.FortyEight
