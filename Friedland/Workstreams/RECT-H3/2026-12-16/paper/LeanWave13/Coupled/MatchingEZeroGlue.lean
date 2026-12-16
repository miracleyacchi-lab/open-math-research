import MatchingDonorLift
import MatchingExteriorGlue

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet MvPolynomial
noncomputable section
variable {a b c r t q : ℕ}

abbrev AssemblyDonorCol (q t : ℕ) := Fin t ⊕ (Fin q × (Fin t ⊕ Unit))

def assemblyDonorMatrix (A : Fin t ⊕ Fin q × Fin t ↪ Fin r) (u : Fin t) :
    Matrix (Fin q × Fin a) (AssemblyDonorCol q t)
      (MvPolynomial (PairVar a b r) ℂ) :=
  fun p s => match s with
    | .inl l => X (A (.inl l), .inl p.2)
    | .inr (j,.inl l) => if p.1 = j then X (A (.inr (j,l)), .inl p.2) else 0
    | .inr (j,.inr _) => if p.1 = j then X (A (.inl u), .inl p.2) else 0

theorem assemblyDonor_column (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (g : Fin c) (u : Fin t) (s : AssemblyDonorCol q t) :
    donorLift E g (rightRaw p (Q (g,u)))
        (fun ji => eval p (assemblyDonorMatrix (multiDonorBlock E Q g) u ji s)) ∈
      thirdLimit (leftRaw p) (rightRaw p) (zbase Q) (multiMotion E Q) := by
  let x := leftRaw p
  let y := rightRaw p
  cases s with
  | inl l =>
    have hE : (fun ji => eval p (assemblyDonorMatrix (multiDonorBlock E Q g) u ji
        (.inl l))) = fun ji => x (Q (g,l)) ji.2 := by
      funext z
      simp [assemblyDonorMatrix,multiDonorBlock,x,leftRaw]; rfl
    rw [hE,donorLift_common]
    exact multi_cross_including_radial _ _ _ _ _ _ _
  | inr w =>
    rcases w with ⟨j,l|_⟩
    · have hE : (fun ji => eval p (assemblyDonorMatrix (multiDonorBlock E Q g) u ji
          (.inr (j,.inl l)))) = fun ji => if ji.1=j then x (Q (E.edge j g,l)) ji.2 else 0 := by
        funext z
        by_cases hz : z.1=j <;> simp [assemblyDonorMatrix,multiDonorBlock,x,leftRaw,hz]; rfl
      rw [hE,donorLift_private]
      exact receiver_right_basis _ _ _ _ _ _ _ _
    · have hE : (fun ji => eval p (assemblyDonorMatrix (multiDonorBlock E Q g) u ji
          (.inr (j,.inr ())))) = fun ji => if ji.1=j then x (Q (g,u)) ji.2 else 0 := by
        funext z
        by_cases hz : z.1=j <;> simp [assemblyDonorMatrix,multiDonorBlock,x,leftRaw,hz]; rfl
      rw [hE,donorLift_private]
      exact ordinary _ _ _ _ _ _

theorem all_donor_columns (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (g : Fin c) (u : Fin t)
    (h : Function.Surjective ((assemblyDonorMatrix (multiDonorBlock E Q g) u).map
      (eval p)).mulVec) (j : Fin q) (x : Coords a) :
    box x (rightRaw p (Q (g,u))) (axis (E.edge j g)) ∈
      thirdLimit (leftRaw p) (rightRaw p) (zbase Q) (multiMotion E Q) := by
  let z := rightRaw p (Q (g,u))
  let w : Fin q × Fin a → ℂ := fun ji => if ji.1=j then x ji.2 else 0
  have hM : donorLift E g z w ∈
      thirdLimit (leftRaw p) (rightRaw p) (zbase Q) (multiMotion E Q) := by
    obtain ⟨v,hv⟩ := h w
    rw [← hv]
    have he : ((assemblyDonorMatrix (multiDonorBlock E Q g) u).map (eval p)).mulVec v =
        ∑ s, v s • (fun ji => eval p (assemblyDonorMatrix (multiDonorBlock E Q g) u ji s)) := by
      funext ji
      simp only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply, Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [he,map_sum]
    simp only [map_smul]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (assemblyDonor_column E Q p g u s)
  have hEq : donorLift E g z w = box x z (axis (E.edge j g)) := by
    exact donorLift_private _ _ _ _ _
  rw [hEq] at hM
  exact hM

/-- Both chart families are imposed on the same raw factor variables.
The output is the actual global integer-grid witness. -/
theorem grid_of_zero_excess_charts (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (hR : ∀ g, ∃ p : PairVar a b r → ℂ,
      Function.Surjective ((exteriorMatrix (multiBlock E Q g)).map (eval p)).mulVec)
    (hD : ∀ g u, ∃ p : PairVar a b r → ℂ,
      Function.Surjective ((assemblyDonorMatrix (multiDonorBlock E Q g) u).map
        (eval p)).mulVec) :
    GridSpan a b c r := by
  let Row : Fin c ⊕ (Fin c × Fin t) → Type := Sum.elim
    (fun _ => Fin a × Fin b) (fun _ => Fin q × Fin a)
  let Col : Fin c ⊕ (Fin c × Fin t) → Type := Sum.elim
    (fun _ => ExteriorCol a b r t (q*t)) (fun _ => AssemblyDonorCol q t)
  let M : ∀ i, Matrix (Row i) (Col i) (MvPolynomial (PairVar a b r) ℂ)
    | .inl g => exteriorMatrix (multiBlock E Q g)
    | .inr (g,u) => assemblyDonorMatrix (multiDonorBlock E Q g) u
  let _ : ∀ i, Fintype (Row i) := fun i => by cases i <;> dsimp [Row] <;> infer_instance
  let _ : ∀ i, Fintype (Col i) := fun i => by cases i <;> dsimp [Col] <;> infer_instance
  obtain ⟨p,hp⟩ := Contact.simultaneous_surjective M (by
    rintro (g|⟨g,u⟩)
    · exact hR g
    · exact hD g u)
  apply grid_of_exterior_charts (multiBlock E Q) p (zbase Q) (multiMotion E Q)
  · intro g
    exact hp (.inl g)
  · intro g u
    change zbase Q (Q (g,u)) = axis g
    exact Q.injective.extend_apply _ _ _
  · intro g l i
    let j := (finProdFinEquiv.symm l : Fin q × Fin t).1
    let u := (finProdFinEquiv.symm l : Fin q × Fin t).2
    let G := (E.edge j).symm g
    have H := all_donor_columns E Q p G u (hp (.inr (G,u))) j (axis i)
    rw [(E.edge j).apply_symm_apply g] at H
    exact H

#print axioms assemblyDonor_column
#print axioms all_donor_columns
#print axioms grid_of_zero_excess_charts
end
end RectangularH3.Boundary.Matching
