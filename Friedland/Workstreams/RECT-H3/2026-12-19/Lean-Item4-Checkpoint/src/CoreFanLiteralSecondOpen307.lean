import CoreFanLiteralLowCommon306

/-! The second-arm span is a genuine open in the original mark coordinates,
including when the raw variables are part of a larger conormal chart.
The marked second factor itself belongs to the actual projected preimage
because its original radial product is one of the generators. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Contact LinearMap
open scoped BigOperators
noncomputable section

theorem fan_literal_second_spans_open307 {a b c r : ℕ} {σ : Type*}
    (e : Arm293 a b c r ↪ σ) (hbr : b ≤ r) :
    Generic (fun u : σ → ℂ =>
      Submodule.span ℂ (Set.range (literalMarkOf294 (u ∘ e)).y) = ⊤) := by
  classical
  let g : Fin b ↪ Fin r := Fin.castLEEmb hbr
  let B : Matrix (Fin b) (Fin b) (MvPolynomial σ ℂ) :=
    Matrix.of fun j i => X (e (g i,.inr (.inl j)))
  let u₀ : σ → ℂ := Function.extend e
    (fun p => match p.2 with
    | .inr (.inl j) => if p.1 = g j then 1 else 0
    | _ => 0) 0
  have hB (u : σ → ℂ) (j i : Fin b) :
      B.map (eval u) j i = (literalMarkOf294 (u ∘ e)).y (g i) j := by
    simp [B,literalMarkOf294]
  have hI : B.map (eval u₀) = 1 := by
    ext j i
    rw [hB]
    change u₀ (e (g i,.inr (.inl j))) = _
    unfold u₀
    rw [Function.Injective.extend_apply e.injective]
    simp [Matrix.one_apply, g.injective.eq_iff, eq_comm]
  have hG := generic_surjective B ⟨u₀, fun z =>
    ⟨z, by rw [hI,Matrix.one_mulVec]⟩⟩
  apply hG.mono
  intro u hu
  have h := LinearMap.range_eq_top.mpr
    (show Function.Surjective (B.map (eval u)).mulVecLin from hu)
  rw [Matrix.range_mulVecLin] at h
  apply top_unique
  rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨g i,funext fun j => (hB u j i).symm⟩

theorem fan_literal_own_radial307 {a b c r : ℕ}
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ)
    (u : Arm293 a b c r → ℂ) (i : Fin r) :
    (literalMarkOf294 u).y i ∈
      ((actualContactSum302 f u).comap ((pairPoly300 i).map (eval u)).mulVecLin).map
        ((pairSecond301 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval u)).mulVecLin := by
  let w : PairArm300 a b → ℂ := Sum.elim 0 ((literalMarkOf294 u).y i)
  refine ⟨w, ?_, funext fun j => pair_second_eval301 u w j⟩
  change (pairPoly300 i).map (eval u) *ᵥ w ∈ actualContactSum302 f u
  have hw : (pairPoly300 i).map (eval u) *ᵥ w = literalRadial302 u i := by
    funext j
    rw [pair_tangent_eval300]
    simp [w,literalRadial302]
  rw [hw]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,rfl⟩)

theorem fan_expected_ge_second_axis307 {a b c : ℕ} (s : Strict a b c) :
    b ≤ expected a b c := by
  let d := a+b+c-2
  let r := expected a b c
  have hd : 0 < d := by have := s.first; have := s.ordered₂; dsimp [d]; omega
  have h₁ : d ≤ 3*c := by
    have := s.ordered₁
    have := s.ordered₂
    dsimp [d]
    omega
  have h₂ : 3*c ≤ a*c := Nat.mul_le_mul_right c (by have := s.first; omega)
  have h₃ : d*b ≤ a*b*c := by
    calc
      d*b ≤ (a*c)*b := Nat.mul_le_mul_right b (h₁.trans h₂)
      _ = a*b*c := by ac_rfl
  have hr : a*b*c ≤ d*r :=
    (ceilDiv_le_iff_le_mul hd).mp (show expected a b c ≤ r from le_rfl)
  by_contra! h
  have hh : d*r < d*b := Nat.mul_lt_mul_of_pos_left h hd
  omega

#print axioms fan_literal_second_spans_open307
#print axioms fan_literal_own_radial307
#print axioms fan_expected_ge_second_axis307
end
end RectangularH3.FortyEight.SmallWide
