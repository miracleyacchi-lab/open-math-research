import MatchingSliceLayout

namespace RectangularH3.Boundary.Matching
open RectangularH3.Packet MvPolynomial

noncomputable section
variable {a b c r t : ℕ}

def leftRaw (p : PairVar a b r → ℂ) : ListOf r a := fun s i => p (s,.inl i)
def rightRaw (p : PairVar a b r → ℂ) : ListOf r b := fun s j => p (s,.inr j)

def placeSlice (g : Fin c) (m : Fin a × Fin b → ℂ) : Ambient a b c :=
  fun p => m (p.1,p.2.1)*axis g p.2.2

theorem column_real (q : (Fin c × Fin t) ↪ Fin r) (hc : 2≤c) (g : Fin c)
    (p : PairVar a b r → ℂ) (j : At a b r t) :
    placeSlice g (fun ij => eval p (matrix (block q hc g) ij j)) ∈
      thirdLimit (leftRaw p) (rightRaw p) (zbase q) (motion q) := by
  let x := leftRaw p
  let y := rightRaw p
  let P := block q hc g
  change placeSlice g (fun ij => eval p (matrix P ij j)) ∈ thirdLimit x y _ _
  rcases j with (⟨d,i|j⟩|s)|⟨l,k⟩
  · have H := owner_left x y (zbase q) (motion q) (owners P d) (axis i)
    have Z : zbase q (owners P d)=axis g := owner_z q hc g d
    rw [Z] at H
    convert H using 1
    funext w
    by_cases hi : i=w.1 <;>
      simp [placeSlice,matrix,sliceMatrix,box,axis,hi,eq_comm,y,rightRaw]
  · have H := owner_right x y (zbase q) (motion q) (owners P d) (axis j)
    have Z : zbase q (owners P d)=axis g := owner_z q hc g d
    rw [Z] at H
    convert H using 1
    funext w
    by_cases hj : j=w.2.1 <;>
      simp [placeSlice,matrix,sliceMatrix,box,axis,hj,eq_comm,x,leftRaw]
  · have H := ordinary x y (zbase q) (motion q) s (axis g)
    convert H using 1
    funext w
    simp only [placeSlice,matrix,sliceMatrix,map_mul,eval_X,box,x,y,leftRaw,rightRaw,mul_assoc]
  · have H := donor_cross q hc g x y l k
    convert H using 1
    funext w
    simp only [placeSlice,matrix,map_mul,eval_X,box,P,x,y,leftRaw,rightRaw,mul_assoc]

/-- Sliced matching case 2: all actual raw factors are shared.
The extra r−c*t labels take zero third factors initially; their third
arms are genuine, and no artificial matched columns are assumed. -/
theorem matching_grid (ha : 2*t≤a) (hb : 2*t≤b) (hc : 2≤c)
    (hslots : c*t≤r) (hbudget : (a-t)*(b-t)-t*t≤r-2*t) :
    GridSpan a b c r := by
  classical
  obtain ⟨q⟩ : Nonempty ((Fin c × Fin t) ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hslots)
  obtain ⟨p,hp⟩ := Contact.simultaneous_surjective
    (I := fun _ : Fin c => Fin a × Fin b)
    (J := fun _ => At a b r t)
    (fun g => matrix (block q hc g))
    (fun g => one_matching_slice (block q hc g) ha hb hbudget)
  let S := thirdLimit (leftRaw p) (rightRaw p) (zbase q) (motion q)
  have hS (g : Fin c) (u : Fin a × Fin b → ℂ) : placeSlice g u ∈ S := by
    obtain ⟨v,rfl⟩ := hp g u
    have hEq : placeSlice g (((matrix (block q hc g)).map (eval p)).mulVec v)
        = ∑ j, v j • placeSlice g (fun ij => eval p (matrix (block q hc g) ij j)) := by
      funext w
      simp only [placeSlice,Matrix.mulVec_apply_eq_sum,Matrix.map_apply,Finset.sum_mul,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hEq]
    exact S.sum_mem fun j _ => S.smul_mem _ (column_real q hc g p j)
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

#print axioms column_real
#print axioms matching_grid
end
end RectangularH3.Boundary.Matching
