import CoreFanActualContactLeft370
import CoreFanDefectSlice315

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap Module RectangularH3.Contact
noncomputable section

/-- The projected label span of one actual left relation. -/
def actualLeftSpan370 {a b c r : ℕ} (u v : Arm293 a b c r → ℂ) :
    Submodule ℂ ((Fin a × Fin b → ℂ) ⧸ rawRadialSpan313 u) :=
  Submodule.span ℂ (Set.range fun i : Fin r => (rawRadialSpan313 u).mkQ
    (literalPairMatrix362 (literalMarkOf294 u) i *ᵥ
      (fun k : PairArm300 a b => v (i,Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) k))))

/-- Only the exact left deficit zero forces this relation span to exhaust
the true contact flag and the actual conormal support to exhaust its
dual flag. No such equality is deduced from stationary saturation alone. -/
theorem actual_left_defect_zero370 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (hf : literalJac293 (literalMarkOf294 (x ∘ e)) *ᵥ (fun i => eval x (f i)) = 0)
    (hRank : ∀ n : Mark293 a b c r, (literalJac293 n).rank ≤
      (literalJac293 (literalMarkOf294 (x ∘ e))).rank)
    (hSupp : ∀ (n : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
      (literalJac293 n).rank = (literalJac293 (literalMarkOf294 (x ∘ e))).rank →
      (literalJac293 n) *ᵥ g = 0 → (slices293 g).rank ≤ (slices293 (fun i => eval x (f i))).rank)
    (v : Arm293 a b c r → ℂ)
    (hv : (literalJac293 (literalMarkOf294 (x ∘ e))).transpose *ᵥ v = 0) :
    let R := rawRadialSpan313 (x ∘ e)
    let S := extendedContact308 e f x
    let G := slices293 (fun i => eval x (f i))
    let P := range ((dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap.comp G.mulVecLin)
    let Q := actualLeftSpan370 (x ∘ e) v
    let E := finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
    G.rank + finrank ℂ Q ≤ E ∧
      (G.rank + finrank ℂ Q = E ↔
        Q = S.map R.mkQ ∧ P = S.dualAnnihilator) := by
  dsimp only
  let R := rawRadialSpan313 (x ∘ e)
  let S := extendedContact308 e f x
  let G := slices293 (fun i => eval x (f i))
  let Q := actualLeftSpan370 (x ∘ e) v
  let E := finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
  let P := range ((dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap.comp G.mulVecLin)
  have hQ : Q ≤ S.map R.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_map_of_mem (actual_left_relation_contact370 e f x hf hRank hSupp v hv i)
  obtain ⟨_,hS,hiff⟩ := actual_flag_support_comparison370 e f x hf
  change G.rank + finrank ℂ (S.map R.mkQ) ≤ E at hS
  change (G.rank + finrank ℂ (S.map R.mkQ) = E ↔ P = S.dualAnnihilator) at hiff
  have hq : finrank ℂ Q ≤ finrank ℂ (S.map R.mkQ) := Submodule.finrank_mono hQ
  change G.rank + finrank ℂ Q ≤ E ∧
    (G.rank + finrank ℂ Q = E ↔ Q = S.map R.mkQ ∧ P = S.dualAnnihilator)
  refine ⟨(Nat.add_le_add_left hq G.rank).trans hS,?_⟩
  constructor
  · intro h
    have hh : G.rank + finrank ℂ (S.map R.mkQ) ≤ G.rank + finrank ℂ Q := by rw [h]; exact hS
    have heq := Submodule.eq_of_le_of_finrank_le hQ (Nat.le_of_add_le_add_left hh)
    exact ⟨heq,hiff.mp (heq ▸ h)⟩
  · rintro ⟨h₁,h₂⟩
    rw [h₁]
    exact hiff.mpr h₂


/-- The same generic maximal-defect Gram point works for every actual
left relation, including whichever one is selected for the charge. -/
theorem actual_left_defect_gram370 {a b c r : ℕ} {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (h : ¬ ComplexSpan a b c r)
    (hR : ∀ u : Arm293 a b c r → ℂ,
      ((literalJacPoly294 a b c r).map (eval u)).rank ≤ Fintype.card I)
    (hSeed : ∃ u : Arm293 a b c r → ℂ,
      Function.Injective (((literalJacPoly294 a b c r).map (eval u)).submatrix
        _root_.id (s ∘ Sum.inl)).mulVec) :
    Generic (fun x : Arm293 a b c r ⊕ J → ℂ =>
      let u := x ∘ Sum.inl
      let R := rawRadialSpan313 u
      let S := extendedContact308 Sum.inl (fanRawWord307 s) x
      let G := slices293 (fun i => eval x (fanRawWord307 s i))
      let P := range ((dotProductEquiv ℂ (Fin a × Fin b)).toLinearMap.comp G.mulVecLin)
      let E := finrank ℂ ((Fin a × Fin b → ℂ) ⧸ R)
      ∀ v : Arm293 a b c r → ℂ,
        (literalJac293 (literalMarkOf294 u)).transpose *ᵥ v = 0 →
        let Q := actualLeftSpan370 u v
        G.rank + finrank ℂ Q ≤ E ∧
          (G.rank + finrank ℂ Q = E ↔ Q = S.map R.mkQ ∧ P = S.dualAnnihilator)) := by
  refine (fan_defect_slice_max_open315 h s hR hSeed).mono ?_
  intro x ⟨hf,hRank,hSupp⟩
  dsimp only
  intro v hv
  rw [eval_literalJac294] at hf
  exact actual_left_defect_zero370 Sum.inl (fanRawWord307 s) x hf hRank hSupp v hv

#print axioms actual_left_defect_gram370
#print axioms actual_left_defect_zero370
end
end RectangularH3.FortyEight.SmallWide
