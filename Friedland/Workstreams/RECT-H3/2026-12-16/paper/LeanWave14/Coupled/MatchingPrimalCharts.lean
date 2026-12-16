import MatchingPrimalLimit
import MatchingOffChart

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet MvPolynomial

noncomputable section
variable {a b c r t q n : ℕ}

def restrictLayout (E : CoupledLayout c q) (e : Fin n ↪ Fin q) : CoupledLayout c n :=
  ⟨fun j => E.edge (e j), fun g _ _ h => e.injective (E.unique g h),
    fun j g => E.ne_self (e j) g⟩

theorem restrict_block_owner (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (e : Fin n ↪ Fin q) (g : Fin c) (i : Fin t) :
    receiverOwners (multiBlock (restrictLayout E e) Q g) i = Q (g,i) := rfl

abbrev PrimalRow (a b n t : ℕ) := (Fin a × Fin b) ⊕ (Fin t × (Fin n × Fin a))
abbrev PrimalCol (a b r t q n : ℕ) := ExteriorCol a b r t (n*t) ⊕ (Fin t × AssemblyDonorCol q t)

/-- All equations are polynomial in a common raw pair variable. The
receiver is the upper block, while the lower block demands zero residual
on each omitted-receiver constraint of the matched donor. -/
def primalMatrix (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (e : Fin n ↪ Fin q) (m : Fin q) (g : Fin c) :
    Matrix (PrimalRow a b n t) (PrimalCol a b r t q n) (MvPolynomial (PairVar a b r) ℂ) :=
  let G := (E.edge m).symm g
  fun p s => match p,s with
    | .inl ij, .inl k => exteriorMatrix (multiBlock (restrictLayout E e) Q g) ij k
    | .inl ij, .inr (u,k) =>
        assemblyDonorMatrix (multiDonorBlock E Q G) u (m,ij.1) k * X (Q (G,u), .inr ij.2)
    | .inr _, .inl _ => 0
    | .inr (u,j,i), .inr (v,k) =>
        if u=v then assemblyDonorMatrix (multiDonorBlock E Q G) u (e j,i) k else 0

theorem primal_exterior_column (E : CoupledLayout c q) (Q : Fin c × Fin t ↪ Fin r)
    (p : PairVar a b r → ℂ) (e : Fin n ↪ Fin q) (m : Fin q) (g : Fin c)
    (he : ∀ j, e j ≠ m)
    (hO : ∀ g u, Function.Surjective
      ((offMatrix (multiDonorBlock E Q g) u e).map (eval p)).mulVec)
    (hs : ∀ j, j ≠ m → j ∈ Set.range e) (s : ExteriorCol a b r t (n*t)) :
    placeSlice g (fun ij => eval p (exteriorMatrix (multiBlock (restrictLayout E e) Q g) ij s)) ∈
      primalLimit E Q p m := by
  let P := multiBlock (restrictLayout E e) Q g
  let x := leftRaw p
  let y := rightRaw p
  change placeSlice g (fun ij => eval p (exteriorMatrix P ij s)) ∈ primalLimit E Q p m
  rcases s with (⟨i,u|v⟩|s)|⟨i,l⟩
  · refine constant_mem fun δ _ => ?_
    have H := owner_left x y (zbase Q) (weightedMotion E Q (matchWeight m δ)) (receiverOwners P i) (axis u)
    have hz : zbase Q (receiverOwners P i)=axis g := Q.injective.extend_apply _ _ _
    rw [hz] at H
    convert H using 1
    funext w
    by_cases hu : u=w.1 <;>
      simp [placeSlice,exteriorMatrix,sliceMatrix,box,axis,hu,eq_comm,y,rightRaw]
  · refine constant_mem fun δ _ => ?_
    have H := owner_right x y (zbase Q) (weightedMotion E Q (matchWeight m δ)) (receiverOwners P i) (axis v)
    have hz : zbase Q (receiverOwners P i)=axis g := Q.injective.extend_apply _ _ _
    rw [hz] at H
    convert H using 1
    funext w
    by_cases hv : v=w.2.1 <;>
      simp [placeSlice,exteriorMatrix,sliceMatrix,box,axis,hv,eq_comm,x,leftRaw]
  · refine constant_mem fun δ _ => ?_
    have H := ordinary x y (zbase Q) (weightedMotion E Q (matchWeight m δ)) s (axis g)
    convert H using 1
    funext w
    simp only [placeSlice,exteriorMatrix,sliceMatrix,map_mul,eval_X,box,x,y,leftRaw,rightRaw,mul_assoc]
  · let j := (finProdFinEquiv.symm l : Fin n × Fin t).1
    let u := (finProdFinEquiv.symm l : Fin n × Fin t).2
    let G := (E.edge (e j)).symm g
    have H := primal_unmatched E Q p m G u (e j) (he j) (axis i) (by
      let target : Fin n × Fin a → ℂ := fun ki => if e ki.1=e j then axis i ki.2 else 0
      obtain ⟨v,hv⟩ := hO G u target
      refine ⟨v,?_⟩
      intro k l hk
      obtain ⟨k',rfl⟩ := hs k hk
      exact congrFun hv (k',l))
    have hG : E.edge (e j) G = g := (E.edge (e j)).apply_symm_apply g
    rw [hG] at H
    convert H using 1
    funext w
    by_cases hi : i=w.1 <;>
      simp [placeSlice,exteriorMatrix,box,axis,hi,eq_comm,rightRaw,P,G,j,u,
        multiBlock,restrictLayout]

#print axioms primal_exterior_column
end
end RectangularH3.Boundary.Matching
