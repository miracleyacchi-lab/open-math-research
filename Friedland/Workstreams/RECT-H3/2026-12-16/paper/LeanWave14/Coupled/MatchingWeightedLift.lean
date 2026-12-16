import MatchingEZeroGlue

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet MvPolynomial
noncomputable section

variable {a b c r t q : ℕ}

/-- One edge weight per offset, applied to the single common point motion. -/
def weightedNeighbors (E : CoupledLayout c q) (w : Fin q → ℂ) (g : Fin c) : Coords c :=
  ∑ j : Fin q, w j • axis (E.edge j g)

def weightedMotion (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r) (w : Fin q → ℂ) :
    ListOf r c :=
  Function.extend Q (fun p => (p.2.val:ℂ) • weightedNeighbors E w p.1) (fun _ => 0)

def weightedLift (E : CoupledLayout c q) (g : Fin c) (z : Coords b) (w : Fin q → ℂ) :
    ((Fin q × Fin a) → ℂ) →ₗ[ℂ] Ambient a b c where
  toFun u := ∑ j : Fin q, w j • box (fun i => u (j,i)) z (axis (E.edge j g))
  map_add' := by
    intro u v
    funext i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, box, add_mul,
      mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro d u
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, box,
      Finset.mul_sum, mul_left_comm, mul_assoc]

theorem weightedLift_common (E : CoupledLayout c q) (g : Fin c) (z : Coords b)
    (w : Fin q → ℂ) (v : Coords a) :
    weightedLift E g z w (fun ji => v ji.2) = box v z (weightedNeighbors E w g) := by
  funext i
  simp only [weightedLift, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, box,
    weightedNeighbors, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem weightedLift_private (E : CoupledLayout c q) (g : Fin c) (z : Coords b)
    (w : Fin q → ℂ) (j : Fin q) (v : Coords a) :
    weightedLift E g z w (fun ji => if ji.1=j then v ji.2 else 0) =
      w j • box v z (axis (E.edge j g)) := by
  funext p
  simp only [weightedLift, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, box,
    Pi.smul_apply, smul_eq_mul, ite_mul, mul_ite, zero_mul, mul_zero]
  simp

theorem weighted_cross (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (x : ListOf r a) (y : ListOf r b) (w : Fin q → ℂ) (g : Fin c) (u v : Fin t) :
    box (x (Q (g,u))) (y (Q (g,v))) (weightedNeighbors E w g) ∈
      thirdLimit x y (zbase Q) (weightedMotion E Q w) := by
  by_cases h : u=v
  · subst v
    exact ordinary _ _ _ _ _ _
  have hv : (u.val:ℂ) ≠ (v.val:ℂ) := by
    intro e
    exact h (Fin.ext (by exact_mod_cast e))
  refine crossed _ _ _ _ _ _ _ _ (sub_ne_zero.mpr hv) ?_ ?_
  · unfold zbase
    rw [Q.injective.extend_apply,Q.injective.extend_apply]
  · unfold weightedMotion
    rw [Q.injective.extend_apply,Q.injective.extend_apply,sub_smul]

theorem weightedLift_apply_col (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (w : Fin q → ℂ) (g : Fin c) (u : Fin t)
    (s : AssemblyDonorCol q t) :
    weightedLift E g (rightRaw p (Q (g,u))) w
        (fun ji => eval p (assemblyDonorMatrix (multiDonorBlock E Q g) u ji s)) ∈
      thirdLimit (leftRaw p) (rightRaw p) (zbase Q) (weightedMotion E Q w) := by
  let x := leftRaw p
  let y := rightRaw p
  let S := thirdLimit x y (zbase Q) (weightedMotion E Q w)
  cases s with
  | inl l =>
    have hE : (fun ji => eval p (assemblyDonorMatrix (multiDonorBlock E Q g) u ji
        (.inl l))) = fun ji => x (Q (g,l)) ji.2 := by
      funext z
      simp [assemblyDonorMatrix,multiDonorBlock,x,leftRaw]; rfl
    rw [hE,weightedLift_common]
    exact weighted_cross _ _ _ _ _ _ _ _
  | inr row =>
    rcases row with ⟨j,l|_⟩
    · have hE : (fun ji => eval p (assemblyDonorMatrix (multiDonorBlock E Q g) u ji
          (.inr (j,.inl l)))) = fun ji => if ji.1=j then x (Q (E.edge j g,l)) ji.2 else 0 := by
        funext z
        by_cases hz : z.1=j <;> simp [assemblyDonorMatrix,multiDonorBlock,x,leftRaw,hz]; rfl
      rw [hE,weightedLift_private]
      apply S.smul_mem
      have H := owner_right x y (zbase Q) (weightedMotion E Q w)
        (Q (E.edge j g,l)) (y (Q (g,u)))
      have he : zbase Q (Q (E.edge j g,l)) = axis (E.edge j g) := Q.injective.extend_apply _ _ _
      rwa [he] at H
    · have hE : (fun ji => eval p (assemblyDonorMatrix (multiDonorBlock E Q g) u ji
          (.inr (j,.inr ())))) = fun ji => if ji.1=j then x (Q (g,u)) ji.2 else 0 := by
        funext z
        by_cases hz : z.1=j <;> simp [assemblyDonorMatrix,multiDonorBlock,x,leftRaw,hz]; rfl
      rw [hE,weightedLift_private]
      exact S.smul_mem _ (ordinary _ _ _ _ _ _)

def donorEval (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r) (p : PairVar a b r → ℂ)
    (g : Fin c) (u : Fin t) :
    (AssemblyDonorCol q t → ℂ) → (Fin q × Fin a) → ℂ :=
  ((assemblyDonorMatrix (multiDonorBlock E Q g) u).map (eval p)).mulVec

theorem weightedLift_donorEval (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (w : Fin q → ℂ) (g : Fin c) (u : Fin t)
    (v : AssemblyDonorCol q t → ℂ) :
    weightedLift E g (rightRaw p (Q (g,u))) w (donorEval E Q p g u v) ∈
      thirdLimit (leftRaw p) (rightRaw p) (zbase Q) (weightedMotion E Q w) := by
  have he : donorEval E Q p g u v =
      ∑ s, v s • (fun ji => eval p (assemblyDonorMatrix (multiDonorBlock E Q g) u ji s)) := by
    funext ji
    simp only [donorEval, Matrix.mulVec_apply_eq_sum, Matrix.map_apply, Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he,map_sum]
  simp only [map_smul]
  exact Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (weightedLift_apply_col E Q p w g u s)

#print axioms weightedLift_donorEval
end
end RectangularH3.Boundary.Matching
