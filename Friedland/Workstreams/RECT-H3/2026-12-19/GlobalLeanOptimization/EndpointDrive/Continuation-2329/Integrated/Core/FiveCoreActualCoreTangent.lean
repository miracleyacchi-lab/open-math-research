import FiveCoreActualGlobalFactorCurve
import FiveCoreOriginalFirstOrderSpan

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix Module Polynomial
open scoped BigOperators

/-- Literal tangent motions in original physical row coordinates.
The last summand uses a realized polynomial quotient path, not a
formal tangent satisfying only an unevaluated compatibility condition. -/
def actualCoreMotions {a b H R : ℕ}
    (X : Fin R → Fin a → ℂ) (Y : Fin R → Fin b → ℂ)
    (P : Matrix (Fin H) (Fin a × Fin b) ℂ) (selected : Fin a → Prop) :
    Set (Fin a → Matrix (Fin H) (Fin b) ℂ) :=
  { D |
    (∃ i, ¬selected i ∧ ∃ E : Matrix (Fin H) (Fin b) ℂ, D = Pi.single i E) ∨
    (∃ i, selected i ∧ ∃ S : Matrix (Fin b) (Fin b) ℂ,
      D = Pi.single i (rowMap P i*S)) ∨
    (∃ S : Matrix (Fin H) (Fin H) ℂ, D = (fun i => rowMap (S*P) i)) ∨
    (∃ (u : Fin R → Fin a → ℂ) (v : Fin R → Fin b → ℂ)
      (F : Matrix (Fin H) (Fin a × Fin b) ℂ[X]),
      F.map (Polynomial.evalRingHom 0) = P ∧ F * actualRadialCurve X u Y v = 0 ∧
        D = (fun i => rowMap (F.map (fun p => p.coeff 1)) i)) }

theorem actual_core_tangent_span
    {a b H R : ℕ}
    (X : Fin R → Fin a → ℂ) (Y : Fin R → Fin b → ℂ)
    (P : Matrix (Fin H) (Fin a × Fin b) ℂ) (selected : Fin a → Prop)
    (hr : Function.Injective (radialColumns X Y).mulVecLin)
    (hq : Function.Surjective P.mulVecLin)
    (he : LinearMap.range (radialColumns X Y).mulVecLin = LinearMap.ker P.mulVecLin)
    (crit : ∀ T : Fin a → Matrix (Fin b) (Fin H) ℂ,
      (∀ i, ¬selected i → T i = 0) →
      (∀ i, selected i → T i * rowMap P i = 0) →
      (∀ S : Matrix (Fin H) (Fin H) ℂ, ∑ i, Matrix.trace (T i * rowMap (S*P) i)=0) →
      (∀ u v (Pdot : Matrix (Fin H) (Fin a × Fin b) ℂ),
        Pdot * radialColumns X Y + P * radialDiff X u Y v = 0 →
          ∑ i, Matrix.trace (T i * rowMap Pdot i) = 0) →
      T = 0) :
    Submodule.span ℂ (actualCoreMotions X Y P selected) = ⊤ := by
  classical
  let R₀ := radialColumns X Y
  obtain ⟨l,hl⟩ := R₀.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hr)
  let L := LinearMap.toMatrix' l
  have hL : L * R₀ = 1 := by
    rw [← LinearMap.toMatrix'_toLin' R₀, ← LinearMap.toMatrix'_comp, Matrix.toLin'_apply',
      hl, LinearMap.toMatrix'_id]
  have hP : P * R₀ = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    have H : R₀.mulVecLin (Pi.single i 1) ∈ LinearMap.ker P.mulVecLin := by
      rw [← he]
      exact ⟨_,rfl⟩
    rw [← Matrix.mulVec_mulVec,Matrix.zero_mulVec]
    exact LinearMap.mem_ker.mp H
  let W := Submodule.span ℂ (actualCoreMotions X Y P selected)
  have Hoff (i) (hi : ¬selected i) (E : Matrix (Fin H) (Fin b) ℂ) : Pi.single i E ∈ W :=
    Submodule.subset_span (Or.inl ⟨i,hi,E,rfl⟩)
  have Hframes (i) (hi : selected i) (S : Matrix (Fin b) (Fin b) ℂ) :
      Pi.single i (rowMap P i*S) ∈ W :=
    Submodule.subset_span (Or.inr (Or.inl ⟨i,hi,S,rfl⟩))
  have Hbase (S : Matrix (Fin H) (Fin H) ℂ) : (fun i => rowMap (S*P) i) ∈ W :=
    Submodule.subset_span (Or.inr (Or.inr (Or.inl ⟨S,rfl⟩)))
  have Hjets u v (Pdot : Matrix (Fin H) (Fin a × Fin b) ℂ)
      (h : Pdot * R₀ + P * radialDiff X u Y v = 0) :
      (fun i => rowMap Pdot i) ∈ W := by
    obtain ⟨F,hF,hAnn,hd⟩ := actual_global_factor_quotient_jet X u Y v P L hP hL
    let D := F.map (fun p => p.coeff 1)
    obtain ⟨S,hS⟩ := physical_jet_eq_chart_add_basis X u Y v P Pdot D he hq h hd
    have hD : (fun i => rowMap D i) ∈ W :=
      Submodule.subset_span (Or.inr (Or.inr (Or.inr ⟨u,v,F,hF,hAnn,rfl⟩)))
    rw [hS]
    exact W.add_mem hD (Hbase S)
  exact original_firstOrder_span_top X Y P selected W Hoff Hframes Hbase Hjets crit

#print axioms actual_core_tangent_span
end RectangularH3.FiveCorePoles.Cotangent
