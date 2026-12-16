import MatchingReceiverExterior
import MatchingSliceGlue

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet MvPolynomial
noncomputable section
variable {a b c r t d : ℕ}

/-- The receiving solver uses only ordinary and owner rows, plus donor
columns when they genuinely belong to the common degeneration. -/
theorem exterior_column_real (P : Fin t ⊕ Fin d ↪ Fin r) (g : Fin c)
    (p : PairVar a b r → ℂ) (z V : ListOf r c)
    (hout : ∀ i, z (receiverOwners P i) = axis g)
    (hd : ∀ l i, box (axis i) (rightRaw p (P (.inr l))) (axis g) ∈
      thirdLimit (leftRaw p) (rightRaw p) z V)
    (j : ExteriorCol a b r t d) :
    placeSlice g (fun ij => eval p (exteriorMatrix P ij j)) ∈
      thirdLimit (leftRaw p) (rightRaw p) z V := by
  let x := leftRaw p
  let y := rightRaw p
  change placeSlice g (fun ij => eval p (exteriorMatrix P ij j)) ∈ thirdLimit x y z V
  rcases j with (⟨i,u|v⟩|s)|⟨l,k⟩
  · have H := owner_left x y z V (receiverOwners P i) (axis u)
    rw [hout] at H
    convert H using 1
    funext w
    by_cases hi : u=w.1 <;>
      simp [placeSlice,exteriorMatrix,sliceMatrix,box,axis,hi,eq_comm,y,rightRaw]
  · have H := owner_right x y z V (receiverOwners P i) (axis v)
    rw [hout] at H
    convert H using 1
    funext w
    by_cases hj : v=w.2.1 <;>
      simp [placeSlice,exteriorMatrix,sliceMatrix,box,axis,hj,eq_comm,x,leftRaw]
  · have H := ordinary x y z V s (axis g)
    convert H using 1
    funext w
    simp only [placeSlice,exteriorMatrix,sliceMatrix,map_mul,eval_X,box,x,y,leftRaw,rightRaw,mul_assoc]
  · have H := hd k l
    convert H using 1
    funext w
    by_cases hi : l=w.1 <;>
      simp [placeSlice,exteriorMatrix,box,axis,hi,eq_comm,rightRaw]

theorem grid_of_exterior_charts (P : Fin c → Fin t ⊕ Fin d ↪ Fin r)
    (p : PairVar a b r → ℂ) (z V : ListOf r c)
    (hs : ∀ g, Function.Surjective ((exteriorMatrix (P g)).map (eval p)).mulVec)
    (hout : ∀ g i, z (receiverOwners (P g) i) = axis g)
    (hd : ∀ g l i, box (axis i) (rightRaw p ((P g) (.inr l))) (axis g) ∈
      thirdLimit (leftRaw p) (rightRaw p) z V) :
    GridSpan a b c r := by
  let S := thirdLimit (leftRaw p) (rightRaw p) z V
  have hS (g : Fin c) (u : Fin a × Fin b → ℂ) : placeSlice g u ∈ S := by
    obtain ⟨v,rfl⟩ := hs g u
    have hEq : placeSlice g (((exteriorMatrix (P g)).map (eval p)).mulVec v)
        = ∑ j, v j • placeSlice g (fun ij => eval p (exteriorMatrix (P g) ij j)) := by
      funext w
      simp only [placeSlice,Matrix.mulVec_apply_eq_sum,Matrix.map_apply,Finset.sum_mul,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hEq]
    exact S.sum_mem fun j _ => S.smul_mem _ (exterior_column_real (P g) g p z V
      (hout g) (hd g) j)
  have ht : S=⊤ := by
    apply top_unique
    intro T _
    have hEq : T = ∑ g : Fin c, placeSlice g (fun ij => T (ij.1,ij.2,g)) := by
      funext w
      simp [placeSlice,axis,Finset.sum_apply,mul_ite]
    rw [hEq]
    exact S.sum_mem fun g _ => hS g _
  obtain ⟨e,_,he⟩ := exists_top ht
  exact grid_of_complex (complex_of_top _ _ _ he)

#print axioms exterior_column_real
#print axioms grid_of_exterior_charts
end
end RectangularH3.Boundary.Matching
