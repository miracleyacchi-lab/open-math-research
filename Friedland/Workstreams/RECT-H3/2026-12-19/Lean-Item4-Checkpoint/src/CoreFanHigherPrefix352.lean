import CoreFanHigherWitness351

/-! The original h rows, not the moving endpoint, still span after every
append. This supplies the genuine prefix map used by the zero-height reserve. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
open scoped BigOperators
noncomputable section

theorem higherOldRow_injective352 {I : Type} (n : ℕ) :
    Function.Injective (fun i : I => higherOldRow214 i n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih (Option.some.inj h)

def higherPrefixEmbedding352 {m N : ℕ} :
    Option (Fin m) ↪ HigherRows213 (Option (Fin m)) N :=
  ⟨fun i => higherOldRow214 i N,higherOldRow_injective352 N⟩

theorem higherRowSum352 {I V D : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]
    (f : (I → V) →ₗ[ℂ] D) (v : I → V) :
    (∑ i, f (Pi.single i (v i))) = f v := by
  rw [←map_sum,LinearMap.sum_single_apply]

theorem higherRows_prefix_spans352 {m N B p : ℕ} {Q : Type}
    [Fintype Q] [DecidableEq Q]
    (e : HigherRows213 (Option (Fin m)) N ≃ Fin p)
    (base : (Option (Fin m) → Fin B → ℂ) →ₗ[ℂ] (Q → ℂ))
    (first : Option (Fin m)) (donor : ℕ → Option (Fin m))
    (A : ℕ → Module.End ℂ (Fin B → ℂ)) (hbase : Function.Surjective base) :
    let f := higherOneMarkedRows214 base first donor A N
    let core := (higherPrefixEmbedding352 (m:=m) (N:=N)).trans e.toEmbedding
    Function.Surjective
      (Matrix.of (fun q (ij : Option (Fin m) × Fin B) =>
        higherRowsMatrix351 e f (core ij.1) q ij.2)).mulVec := by
  let f := higherOneMarkedRows214 base first donor A N
  let core := (higherPrefixEmbedding352 (m:=m) (N:=N)).trans e.toEmbedding
  change Function.Surjective
    (Matrix.of (fun q (ij : Option (Fin m) × Fin B) =>
      higherRowsMatrix351 e f (core ij.1) q ij.2)).mulVec
  intro q
  obtain ⟨v,hv⟩ := hbase q
  refine ⟨fun ij => v ij.1 ij.2,?_⟩
  funext t
  change (∑ ij : Option (Fin m) × Fin B,
      higherRowsMatrix351 e f (core ij.1) t ij.2 * v ij.1 ij.2) = q t
  rw [Fintype.sum_prod_type]
  change (∑ i : Option (Fin m), (higherRowsMatrix351 e f (core i)).mulVecLin (v i) t) = q t
  simp only [higherRowsMatrix_row351]
  have he (i : Option (Fin m)) : e.symm (core i) = higherOldRow214 i N := by
    change e.symm (e (higherOldRow214 i N)) = _
    exact e.symm_apply_apply _
  simp only [he,f,higherOneMarked_retains_old214]
  rw [←Finset.sum_apply,higherRowSum352,hv]

#print axioms higherRows_prefix_spans352
end
end RectangularH3.FortyEight.SmallWide
