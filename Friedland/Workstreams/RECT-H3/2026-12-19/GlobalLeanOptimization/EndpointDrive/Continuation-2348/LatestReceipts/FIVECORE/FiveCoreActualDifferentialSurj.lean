import FiveCoreActualCoreTangent

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix Polynomial
open scoped BigOperators

variable {a b H R : ℕ}

private theorem radialDiff_add
    (X : Fin R → Fin a → ℂ) (Y : Fin R → Fin b → ℂ)
    (u u' : Fin R → Fin a → ℂ) (v v' : Fin R → Fin b → ℂ) :
    radialDiff X (u+u') Y (v+v') = radialDiff X u Y v + radialDiff X u' Y v' := by
  apply Matrix.ext
  rintro ⟨i,j⟩ k
  change (u k i + u' k i) * Y k j + X k i * (v k j + v' k j) =
    (u k i * Y k j + X k i * v k j) + (u' k i * Y k j + X k i * v' k j)
  ring

private theorem radialDiff_smul
    (X : Fin R → Fin a → ℂ) (Y : Fin R → Fin b → ℂ)
    (u : Fin R → Fin a → ℂ) (v : Fin R → Fin b → ℂ) (z : ℂ) :
    radialDiff X (z • u) Y (z • v) = z • radialDiff X u Y v := by
  apply Matrix.ext
  rintro ⟨i,j⟩ k
  change (z*u k i)*Y k j + X k i*(z*v k j) =
    z*(u k i*Y k j+X k i*v k j)
  ring

private theorem radialDiff_zero (X : Fin R → Fin a → ℂ) (Y : Fin R → Fin b → ℂ) :
    radialDiff X 0 Y 0 = 0 := by
  apply Matrix.ext
  rintro ⟨i,j⟩ k
  change 0 * Y k j + X k i * 0 = 0
  simp

/-- Actual original first-order image: compatible product and quotient
jets with selected-row frames and no constraint in unselected dummy
coordinates. This carrier is a subspace, not merely a formal span. -/
def originalCompatibleDifferential
    (X : Fin R → Fin a → ℂ) (Y : Fin R → Fin b → ℂ)
    (P : Matrix (Fin H) (Fin a × Fin b) ℂ) (selected : Fin a → Prop) :
    Submodule ℂ (Fin a → Matrix (Fin H) (Fin b) ℂ) where
  carrier := { D |
    ∃ (u : Fin R → Fin a → ℂ) (v : Fin R → Fin b → ℂ)
      (Q : Matrix (Fin H) (Fin a × Fin b) ℂ)
      (S : Fin a → Matrix (Fin b) (Fin b) ℂ) (E : Fin a → Matrix (Fin H) (Fin b) ℂ),
      Q * radialColumns X Y + P * radialDiff X u Y v = 0 ∧
      (∀ i, selected i → E i = 0) ∧
      (∀ i, D i = rowMap Q i + rowMap P i * S i + E i) }
  zero_mem' := by
    refine ⟨0,0,0,0,0,?_,by simp,?_⟩
    · rw [radialDiff_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero]
    · intro i
      have hZero : rowMap (0 : Matrix (Fin H) (Fin a × Fin b) ℂ) i = 0 := rfl
      simp [hZero,Matrix.mul_zero]
  add_mem' := by
    rintro D D' ⟨u,v,Q,S,E,hQ,hE,hD⟩ ⟨u',v',Q',S',E',hQ',hE',hD'⟩
    refine ⟨u+u',v+v',Q+Q',S+S',E+E',?_,?_,?_⟩
    · rw [radialDiff_add,Matrix.add_mul,Matrix.mul_add]
      have h : Q * radialColumns X Y + Q' * radialColumns X Y +
          (P * radialDiff X u Y v + P * radialDiff X u' Y v') =
            (Q * radialColumns X Y + P * radialDiff X u Y v) +
              (Q' * radialColumns X Y + P * radialDiff X u' Y v') := by abel
      rw [h,hQ,hQ',add_zero]
    · intro i hi
      change E i + E' i = 0
      rw [hE i hi,hE' i hi,add_zero]
    · intro i
      change D i + D' i = (rowMap Q i + rowMap Q' i) + rowMap P i * (S i+S' i) + (E i+E' i)
      rw [hD i,hD' i,Matrix.mul_add]
      abel
  smul_mem' := by
    rintro z D ⟨u,v,Q,S,E,hQ,hE,hD⟩
    refine ⟨z • u,z • v,z • Q,z • S,z • E,?_,?_,?_⟩
    · rw [radialDiff_smul, Matrix.smul_mul,Matrix.mul_smul,← smul_add,hQ,smul_zero]
    · intro i hi
      change z • E i = 0
      rw [hE i hi,smul_zero]
    · intro i
      change z • D i = z • rowMap Q i + rowMap P i * (z • S i) + z • E i
      rw [hD i,Matrix.mul_smul,smul_add,smul_add]

/-- Pointwise differential surjectivity into the actual selected image
presentation, with an explicit single compatible jet per target.
The allowed jet can be realized by the physical polynomial quotient
curve and a common quotient frame using physical_jet_eq_chart_add_basis. -/
theorem original_compatible_differential_surjective
    (X : Fin R → Fin a → ℂ) (Y : Fin R → Fin b → ℂ)
    (P : Matrix (Fin H) (Fin a × Fin b) ℂ) (selected : Fin a → Prop)
    (hP : P * radialColumns X Y = 0)
    (crit : ∀ T : Fin a → Matrix (Fin b) (Fin H) ℂ,
      (∀ i, ¬selected i → T i = 0) →
      (∀ i, selected i → T i * rowMap P i = 0) →
      (∀ S : Matrix (Fin H) (Fin H) ℂ, ∑ i, Matrix.trace (T i * rowMap (S*P) i)=0) →
      (∀ u v (Pdot : Matrix (Fin H) (Fin a × Fin b) ℂ),
        Pdot * radialColumns X Y + P * radialDiff X u Y v = 0 →
          ∑ i, Matrix.trace (T i * rowMap Pdot i) = 0) →
      T = 0) :
    originalCompatibleDifferential X Y P selected = ⊤ := by
  classical
  apply original_firstOrder_span_top X Y P selected _ _ _ _ _ crit
  · intro i hi E
    refine ⟨0,0,0,0,Pi.single i E,?_,?_,?_⟩
    · rw [radialDiff_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero]
    · intro j hj
      have H : j ≠ i := fun h => hi (h ▸ hj)
      simp [H]
    · intro j
      have hZero : rowMap (0 : Matrix (Fin H) (Fin a × Fin b) ℂ) j = 0 := rfl
      simp [hZero,Matrix.mul_zero]
  · intro i hi S
    refine ⟨0,0,0,Pi.single i S,0,?_,by simp,?_⟩
    · rw [radialDiff_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero]
    · intro j
      have hZero : rowMap (0 : Matrix (Fin H) (Fin a × Fin b) ℂ) j = 0 := rfl
      change (Pi.single i (rowMap P i * S) : Fin a → Matrix (Fin H) (Fin b) ℂ) j =
        rowMap (0 : Matrix (Fin H) (Fin a × Fin b) ℂ) j +
          rowMap P j * (Pi.single i S : Fin a → Matrix (Fin b) (Fin b) ℂ) j + 0
      by_cases E : j=i
      · subst j
        simp [hZero]
      · simp [hZero,E,Matrix.mul_zero]
  · intro S
    refine ⟨0,0,S*P,0,0,?_,by simp,?_⟩
    · rw [Matrix.mul_assoc,hP,radialDiff_zero,Matrix.mul_zero,Matrix.mul_zero,add_zero]
    · intro i
      change rowMap (S*P) i = rowMap (S*P) i + rowMap P i * 0 + 0
      rw [Matrix.mul_zero,add_zero,add_zero]
  · intro u v Q hQ
    refine ⟨u,v,Q,0,0,hQ,by simp,?_⟩
    intro i
    change rowMap Q i = rowMap Q i + rowMap P i * 0 + 0
    rw [Matrix.mul_zero,add_zero,add_zero]

#print axioms original_compatible_differential_surjective
end RectangularH3.FiveCorePoles.Cotangent
