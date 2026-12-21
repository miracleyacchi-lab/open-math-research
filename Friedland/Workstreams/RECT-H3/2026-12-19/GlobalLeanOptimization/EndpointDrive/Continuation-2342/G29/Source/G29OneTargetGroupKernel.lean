import G29OneTargetKernelBudget
import G29OneTargetFullSpark
import Mathlib.Data.Finset.Card

namespace RectangularH3.G29OneTarget
open Matrix
open scoped BigOperators

theorem complementary_columns_of_full_spark {m k : Nat} (hkm : k≤m)
    (F : Matrix (Fin k) (Fin m) ℂ)
    (hF : ∀ e : Fin k ↪ Fin m, Function.Injective (F.submatrix id e).mulVec)
    (S : Finset (Fin m)) (hc : Sᶜ.card≤k) :
    LinearIndependent ℂ (fun j : {j : Fin m // j ∉ S} => F.col j.val) := by
  classical
  obtain ⟨U,hU₁,_,hU₂⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ Sᶜ) hc (by simpa using hkm)
  have hcard : Fintype.card U = k := by simpa using hU₂
  let e : U ≃ Fin k := (Fintype.equivFin U).trans (finCongr hcard)
  let emb : Fin k ↪ Fin m := ⟨fun j => (e.symm j).val,
    fun a b h => e.symm.injective (Subtype.ext h)⟩
  let lift : {j : Fin m // j ∉ S} → Fin k := fun j =>
    e ⟨j.val,hU₁ (Finset.mem_compl.mpr j.property)⟩
  have hlift : Function.Injective lift := by
    intro a b h
    have z := congrArg Subtype.val (e.injective h)
    exact Subtype.ext z
  have hI := (Matrix.mulVec_injective_iff.mp (hF emb)).comp lift hlift
  have he : (F.submatrix id emb).col ∘ lift =
    (fun j : {j : Fin m // j ∉ S} => F.col j.val) := by
    funext j i
    change F i (e.symm (e ⟨j.val,hU₁ (Finset.mem_compl.mpr j.property)⟩)).val = F i j.val
    rw [Equiv.symm_apply_apply]
  rwa [he] at hI

/-- The kernel coefficient columns really remain independent after deleting
all but the current group's labels other than its evaluation label. -/
theorem native_truncated_kernel_independent {m k d : Nat} (hkm : k≤m)
    (F : Matrix (Fin k) (Fin m) ℂ)
    (hF : ∀ e : Fin k ↪ Fin m, Function.Injective (F.submatrix id e).mulVec)
    (S : Finset (Fin m)) (hc : Sᶜ.card≤k)
    (N : Matrix (Fin m) (Fin d) ℂ) (hN : Function.Injective N.mulVec)
    (hker : ∀ x, F.mulVec (N.mulVec x)=0) :
    LinearIndependent ℂ (fun j (a : S) => N a.val j) := by
  have hI := kernel_restrict_of_complement_independent (Matrix.toLin' F) S F.col
    (fun x => by funext i; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm])
    (complementary_columns_of_full_spark hkm F hF S hc)
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  intro x y hxy
  apply hN
  suffices hh : (⟨N.mulVec x,LinearMap.mem_ker.mpr
        ((Matrix.toLin'_apply F _).trans (hker x))⟩ : (Matrix.toLin' F).ker) =
      ⟨N.mulVec y,LinearMap.mem_ker.mpr
        ((Matrix.toLin'_apply F _).trans (hker y))⟩ by
    exact congrArg Subtype.val hh
  apply hI
  funext a
  have h := congrFun hxy a
  simpa [Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, mul_comm] using h

#print axioms native_truncated_kernel_independent
end RectangularH3.G29OneTarget
