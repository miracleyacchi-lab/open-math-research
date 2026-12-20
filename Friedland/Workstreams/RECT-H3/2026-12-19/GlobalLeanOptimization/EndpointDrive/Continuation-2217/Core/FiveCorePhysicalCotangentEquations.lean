import FiveCoreOriginalCotangent

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix LinearMap
open scoped BigOperators

def radialColumns {a b r : ℕ} (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) :
    Matrix (Fin a × Fin b) (Fin r) ℂ := fun (i,j) k => x k i*y k j

def radialDiff {a b r : ℕ}
    (x u : Fin r → Fin a → ℂ) (y v : Fin r → Fin b → ℂ) :
    Matrix (Fin a × Fin b) (Fin r) ℂ := fun (i,j) k => u k i*y k j+x k i*v k j

theorem radialDiff_single_fst {a b r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Fin r) (i : Fin a) :
    radialDiff x (Pi.single s (Pi.single (f := fun _ : Fin a => ℂ) i 1)) y 0 =
      Matrix.vecMulVec (fun j : Fin a × Fin b => (Pi.single (f := fun _ : Fin a => ℂ) i 1) j.1*y s j.2) (Pi.single s 1) := by
  apply Matrix.ext
  rintro ⟨j,k⟩ t
  by_cases ht : t=s
  · subst t
    simp [radialDiff, Matrix.vecMulVec]
  · simp [radialDiff, Matrix.vecMulVec, ht]

theorem radialDiff_single_snd {a b r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (s : Fin r) (j : Fin b) :
    radialDiff x 0 y (Pi.single s (Pi.single (f := fun _ : Fin b => ℂ) j 1)) =
      Matrix.vecMulVec (fun i : Fin a × Fin b => x s i.1*(Pi.single (f := fun _ : Fin b => ℂ) j 1) i.2) (Pi.single s 1) := by
  apply Matrix.ext
  rintro ⟨i,k⟩ t
  by_cases ht : t=s
  · subst t
    simp [radialDiff, Matrix.vecMulVec]
  · simp [radialDiff, Matrix.vecMulVec, ht]

theorem physical_single_trace {a b h r : ℕ}
    (P : Matrix (Fin h) (Fin a × Fin b) ℂ)
    (β : Matrix (Fin r) (Fin h) ℂ) (d : Fin a × Fin b → ℂ) (s : Fin r) :
    Matrix.trace (P*Matrix.vecMulVec d (Pi.single s 1)*β) = β.row s ⬝ᵥ (P *ᵥ d) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.single_one_vecMul, Matrix.trace_vecMulVec,
    dotProduct_comm]

/-- Literal POLES §1 first-order condition: for each allowed raw product
variation dR, the same quotient equation Pdot R + P dR = 0 has a lift.
The imposed trace annihilator on these genuine first-order lifts yields
the original separate first and second variable equations on β. -/
theorem original_two_variable_singularity {a b h r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (P : Matrix (Fin h) (Fin a × Fin b) ℂ)
    (T : Fin a → Matrix (Fin b) (Fin h) ℂ)
    (β : Matrix (Fin r) (Fin h) ℂ)
    (L : Matrix (Fin r) (Fin a × Fin b) ℂ)
    (hL : L*radialColumns x y = 1)
    (hFactor : stackRows T = radialColumns x y * β)
    (hAnnihilate : ∀ u v (Pdot : Matrix (Fin h) (Fin a × Fin b) ℂ),
      Pdot * radialColumns x y + P * radialDiff x u y v = 0 →
        ∑ i, Matrix.trace (T i * rowMap Pdot i) = 0) :
    (∀ s i, β.row s ⬝ᵥ (P *ᵥ (fun j : Fin a × Fin b => (Pi.single (f := fun _ : Fin a => ℂ) i 1) j.1*y s j.2)) = 0) ∧
    (∀ s j, β.row s ⬝ᵥ (P *ᵥ (fun i : Fin a × Fin b => x s i.1*(Pi.single (f := fun _ : Fin b => ℂ) j 1) i.2)) = 0) := by
  have hTrace : ∀ u v, Matrix.trace (P*radialDiff x u y v*β) = 0 := by
    intro u v
    let d := radialDiff x u y v
    let Pdot := -(P*d*L)
    have hP : Pdot * radialColumns x y = -(P*d) := by
      change -(P*d*L) * radialColumns x y = -(P*d)
      rw [Matrix.neg_mul, Matrix.mul_assoc (P*d), hL, Matrix.mul_one]
    have hV : Pdot * radialColumns x y + P * radialDiff x u y v = 0 := by
      rw [hP,show radialDiff x u y v = d from rfl,neg_add_cancel]
    have ht := hAnnihilate u v Pdot hV
    rw [← original_trace_pairing, hFactor, ← Matrix.mul_assoc, hP,
      Matrix.neg_mul, Matrix.trace_neg, neg_eq_zero] at ht
    exact ht
  constructor
  · intro s i
    have hh := hTrace (Pi.single s (Pi.single (f := fun _ : Fin a => ℂ) i 1)) 0
    rw [radialDiff_single_fst,physical_single_trace] at hh
    exact hh
  · intro s j
    have hh := hTrace 0 (Pi.single s (Pi.single (f := fun _ : Fin b => ℂ) j 1))
    rw [radialDiff_single_snd,physical_single_trace] at hh
    exact hh

/-- Both row families of POLES (1) arise by extracting the original
coordinates of the same radial factorization, including omitted rows. -/
theorem original_selected_unselected_readback {a b h r : ℕ}
    (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ)
    (P : Matrix (Fin h) (Fin a × Fin b) ℂ)
    (T : Fin a → Matrix (Fin b) (Fin h) ℂ)
    (β : Matrix (Fin r) (Fin h) ℂ)
    (selected : Fin a → Prop)
    (hFactor : stackRows T = radialColumns x y * β)
    (hOff : ∀ i, ¬selected i → T i = 0)
    (hOn : ∀ i, selected i → T i * rowMap P i = 0) :
    (∀ i, ¬selected i → ∀ j k, (∑ s, x s i*y s j*β s k)=0) ∧
    (∀ i, selected i → ∀ j l,
      (∑ s, x s i*y s j*(∑ k, β s k * P k (i,l)))=0) := by
  have hfac := fun i j k => congrFun (congrFun hFactor (i,j)) k
  constructor
  · intro i hi j k
    have H := hfac i j k
    change T i j k = ∑ s, x s i*y s j*β s k at H
    rw [hOff i hi] at H
    exact H.symm
  · intro i hi j l
    have H := congrFun (congrFun (hOn i hi) j) l
    change (∑ k, T i j k * P k (i,l)) = 0 at H
    have hT (k : Fin h) : T i j k = ∑ s, x s i*y s j*β s k := hfac i j k
    simp only [hT, Finset.sum_mul] at H
    rw [Finset.sum_comm] at H
    simpa only [Finset.mul_sum, mul_assoc] using H

#print axioms original_two_variable_singularity
#print axioms original_selected_unselected_readback
end RectangularH3.FiveCorePoles.Cotangent
