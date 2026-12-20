import FiveCoreActualOriginalCriterion
import FiveCoreGrassmannCotangent
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix Module LinearMap
open scoped BigOperators

/-- The original cotangent criterion gives the whole first-order
span. The subspace must contain the actual allowable motions:
unselected slots, chosen row frames, common quotient frames, and
factor/quotient jet pairs satisfying the differentiated radial identity. -/
theorem original_firstOrder_span_top
    {a b H R : ℕ}
    (X : Fin R → Fin a → ℂ) (Y : Fin R → Fin b → ℂ)
    (P : Matrix (Fin H) (Fin a × Fin b) ℂ) (selected : Fin a → Prop)
    (W : Submodule ℂ (Fin a → Matrix (Fin H) (Fin b) ℂ))
    (off : ∀ i, ¬selected i → ∀ D : Matrix (Fin H) (Fin b) ℂ, Pi.single i D ∈ W)
    (frames : ∀ i, selected i → ∀ S : Matrix (Fin b) (Fin b) ℂ,
      Pi.single i (rowMap P i * S) ∈ W)
    (quotientFrames : ∀ S : Matrix (Fin H) (Fin H) ℂ, (fun i => rowMap (S*P) i) ∈ W)
    (physicalJets : ∀ u v (Pdot : Matrix (Fin H) (Fin a × Fin b) ℂ),
      Pdot * radialColumns X Y + P * radialDiff X u Y v = 0 →
        (fun i => rowMap Pdot i) ∈ W)
    (crit : ∀ T : Fin a → Matrix (Fin b) (Fin H) ℂ,
      (∀ i, ¬selected i → T i = 0) →
      (∀ i, selected i → T i * rowMap P i = 0) →
      (∀ S : Matrix (Fin H) (Fin H) ℂ, ∑ i, Matrix.trace (T i * rowMap (S*P) i)=0) →
      (∀ u v (Pdot : Matrix (Fin H) (Fin a × Fin b) ℂ),
        Pdot * radialColumns X Y + P * radialDiff X u Y v = 0 →
          ∑ i, Matrix.trace (T i * rowMap Pdot i) = 0) →
      T = 0) :
    W = ⊤ := by
  classical
  apply (Submodule.dualAnnihilator_eq_bot_iff).mp
  apply le_antisymm _ bot_le
  intro L hL
  have annih := (W.mem_dualAnnihilator L).mp hL
  let ℓ (i : Fin a) : Dual ℂ (Matrix (Fin H) (Fin b) ℂ) :=
    L.comp (LinearMap.single ℂ (fun _ : Fin a => Matrix (Fin H) (Fin b) ℂ) i)
  let T := fun i => traceDualMatrix (ℓ i)
  have liftRow (i : Fin a) (D : Matrix (Fin H) (Fin b) ℂ) :
      L (Pi.single i D) = Matrix.trace (T i * D) := traceDualMatrix_apply (ℓ i) D
  have allRows (D : Fin a → Matrix (Fin H) (Fin b) ℂ) :
      L D = ∑ i, Matrix.trace (T i * D i) := by
    have hq : (∑ i, Pi.single i (D i)) = D := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      L D = L (∑ i, Pi.single i (D i)) := congrArg L hq.symm
      _ = ∑ i, Matrix.trace (T i * D i) := by simp only [map_sum,liftRow]
  have hoff i (hi : ¬selected i) : T i = 0 := by
    apply Matrix.ext_iff_trace_mul_right.2
    intro D
    rw [← liftRow, Matrix.zero_mul,Matrix.trace_zero]
    exact annih _ (off i hi D)
  have hframe i (hi : selected i) : T i * rowMap P i = 0 := by
    apply (traceDualMatrix_kills_row_frame_iff (ℓ i) (rowMap P i)).mp
    intro S
    change L (Pi.single i (rowMap P i*S)) = 0
    exact annih _ (frames i hi S)
  have hquot (S : Matrix (Fin H) (Fin H) ℂ) :
      ∑ i, Matrix.trace (T i * rowMap (S*P) i) = 0 := by
    rw [← allRows (fun i => rowMap (S*P) i)]
    exact annih _ (quotientFrames S)
  have hjet u v (Pdot : Matrix (Fin H) (Fin a × Fin b) ℂ)
      (h : Pdot * radialColumns X Y + P * radialDiff X u Y v = 0) :
      ∑ i, Matrix.trace (T i * rowMap Pdot i) = 0 := by
    rw [← allRows (fun i => rowMap Pdot i)]
    exact annih _ (physicalJets u v Pdot h)
  have hz := crit T hoff hframe hquot hjet
  change L = 0
  apply LinearMap.ext
  intro D
  rw [allRows,hz]
  simp [Matrix.zero_mul]

#print axioms original_firstOrder_span_top
end RectangularH3.FiveCorePoles.Cotangent
