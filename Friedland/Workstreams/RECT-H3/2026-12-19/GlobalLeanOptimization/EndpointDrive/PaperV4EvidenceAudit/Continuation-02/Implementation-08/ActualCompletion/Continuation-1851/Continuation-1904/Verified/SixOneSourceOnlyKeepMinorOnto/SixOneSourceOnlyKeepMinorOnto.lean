import SixOneCommonSurj140
import SixOneSourceOnlyRawMinor
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section

def sourceOnlyMiddlePolynomial {I T L P N : Type*} [Fintype N]
    (Z : L → T → ℂ) (ev : P → L) (nb : P → N → L) (rate w : P → N → ℂ) :
    Matrix (I × T) (L ⊕ P) (MvPolynomial (I × L) ℂ) :=
  Matrix.fromCols
    (Matrix.of fun p l => X (p.1,l) * C (Z l p.2))
    (Matrix.of fun p d => (∑ j, X (p.1,nb d j) * C (rate d j) * C (w d j)) *
      C (Z (ev d) p.2))

theorem sourceOnlyMiddlePolynomial_eval {I T L P N : Type*} [Fintype N]
    (Z : L → T → ℂ) (ev : P → L) (nb : P → N → L) (rate w : P → N → ℂ)
    (x : I × L → ℂ) :
    ((sourceOnlyMiddlePolynomial (I:=I) Z ev nb rate w).map (eval x)) =
      sourceOnlyPhysicalMatrix (fun i j => x (i,j)) Z ev nb rate w := by
  ext p c
  cases c <;> simp [sourceOnlyMiddlePolynomial,sourceOnlyPhysicalMatrix,map_sum]

theorem sourceOnly_keep_minor_and_onto {I T L P N R : Type} [Fintype I] [Fintype L]
    [Fintype N] [Fintype R] [DecidableEq R]
    (Z : L → T → ℂ) (ev : P → L) (nb : P → N → L) (rate w : P → N → ℂ)
    (rows : R → I × T) (cols : R → L ⊕ P)
    (card : Fintype.card I ≤ Fintype.card L)
    (Y : I → L → ℂ)
    (hn : ((sourceOnlyPhysicalMatrix Y Z ev nb rate w).submatrix rows cols).det ≠ 0) :
    ∃ Y' : I → L → ℂ,
      ((sourceOnlyPhysicalMatrix Y' Z ev nb rate w).submatrix rows cols).det ≠ 0 ∧
      Function.Surjective (Matrix.of Y').mulVec := by
  classical
  let M := sourceOnlyMiddlePolynomial (I:=I) Z ev nb rate w
  let D := (M.submatrix rows cols).det
  have hD : D ≠ 0 := by
    intro h
    have hv := congrArg (eval (fun p : I × L => Y p.1 p.2)) h
    rw [RingHom.map_det,RingHom.mapMatrix_apply,← Matrix.submatrix_map,
      sourceOnlyMiddlePolynomial_eval,map_zero] at hv
    exact hn hv
  let A : Matrix I L (MvPolynomial (I × L) ℂ) := Matrix.of (fun i j => X (i,j))
  have hA : ∃ p : I × L → ℂ, Function.Surjective (A.map (eval p)).mulVec := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
    let q : I × L → ℂ := fun z => if z.2=e z.1 then 1 else 0
    refine ⟨q, fun t => ?_⟩
    let v : L → ℂ := fun j =>
      if h : j ∈ Set.range e then t (e.toEquivRange.symm ⟨j,h⟩) else 0
    refine ⟨v,?_⟩
    funext i
    simp only [mulVec,dotProduct,A,Matrix.map_apply,Matrix.of_apply,eval_X,q]
    rw [Finset.sum_eq_single (e i)]
    · have he : e i ∈ Set.range e := ⟨i,rfl⟩
      simp only [if_true,one_mul,v,dif_pos he]
      exact congrArg t (e.toEquivRange.symm_apply_apply i)
    · intro j _ hj
      rw [if_neg hj,zero_mul]
    · simp
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨p, hp, hsurj⟩ := normalized_common_receiver_open
    (fun _ : Unit => A) (fun _ => hA) hD
  refine ⟨fun i j => p (i,j),?_,?_⟩
  · rw [RingHom.map_det,RingHom.mapMatrix_apply,← Matrix.submatrix_map,
      sourceOnlyMiddlePolynomial_eval] at hp
    exact hp
  · have he : A.map (eval p) = Matrix.of (fun i j => p (i,j)) := by ext; simp [A]
    exact he ▸ hsurj ()
end
end RectangularH3.FirstAxes.SixOne
