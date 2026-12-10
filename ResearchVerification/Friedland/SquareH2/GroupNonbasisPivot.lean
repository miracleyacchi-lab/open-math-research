import ResearchVerification.Friedland.SquareH2.ParallelAffinePivot
import ResearchVerification.Friedland.SquareH2.GroupBasisSelection

/-! Step 3 of the sharp pair-group proof. The selected basis vectors
have already been recovered with one polynomial denominator D.
For each nonbasis label introduce only its actual h or q image
coefficients and solve the affine equations against the SAME A.
No new independent copy of a basis vector or inverse matrix is
introduced. Every reconstructed y has a single common denominator. -/

namespace ResearchVerification.Friedland.SquareH2.GroupNonbasisPivot

open MvPolynomial Matrix
open scoped BigOperators

variable {P I J R B : Type} {K : R → Type} {N : ℕ}

abbrev OldParam (P : Type) (K : R → Type) := P ⊕ (Σ r : R,K r)
abbrev RowPivot (R I : Type) (N : ℕ) := ∀ _r : R,Fin N ↪ I
abbrev ColPivot (R J : Type) (N : ℕ) := ∀ _r : R,Fin N ↪ J

abbrev Params (P : Type) (K : R → Type) (e : ColPivot R J N) :=
  ParallelAffinePivot.Params (OldParam P K) e

def coeffPack (x : P → ℂ) (a : ∀ r,K r → ℂ) : OldParam P K → ℂ :=
  Sum.elim x (fun u => a u.1 u.2)

def pack (e : ColPivot R J N) (x : P → ℂ)
    (a : ∀ r,K r → ℂ) (y : R → J → ℂ) : Params P K e → ℂ :=
  ParallelAffinePivot.pack e (coeffPack x a) y

def liftOld (e : ColPivot R J N) (p : P) : Params P K e :=
  .inl (.inl p)

noncomputable def matrixPoly (A : I → J → MvPolynomial P ℂ)
    (D : MvPolynomial P ℂ) (_r : R) (i : I) (j : J) :
    MvPolynomial (OldParam P K) ℂ :=
  rename Sum.inl (D*A i j)

noncomputable def rhsPoly [Fintype J] [∀ r,Fintype (K r)]
    (A : I → J → MvPolynomial P ℂ) (Y : B → J → MvPolynomial P ℂ)
    (idx : ∀ r,K r → B) (r : R) (i : I) :
    MvPolynomial (OldParam P K) ℂ :=
  ∑ k,X (.inr ⟨r,k⟩)*∑ j,rename Sum.inl (A i j*Y (idx r k) j)

theorem eval_matrix (A : I → J → MvPolynomial P ℂ)
    (D : MvPolynomial P ℂ) (x : P → ℂ) (a : ∀ r,K r → ℂ) (r : R) :
    (fun i j => eval (coeffPack x a) (matrixPoly A D r i j)) =
      eval x D • ((fun i j => eval x (A i j)) : Matrix I J ℂ) := by
  funext i j
  have H : coeffPack x a ∘ Sum.inl=x := rfl
  simp [matrixPoly,eval_rename,H]

theorem eval_rhs [Fintype J] [∀ r,Fintype (K r)]
    (A : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : B → J → MvPolynomial P ℂ) (idx : ∀ r,K r → B)
    (x : P → ℂ) (a : ∀ r,K r → ℂ) (v : B → J → ℂ)
    (hv : ∀ k j,eval x (Y k j)=eval x D*v k j) (r : R) (i : I) :
    eval (coeffPack x a) (rhsPoly A Y idx r i)=
      eval x D*∑ k,a r k*Matrix.mulVec (fun i j => eval x (A i j)) (v (idx r k)) i := by
  have H : coeffPack x a ∘ Sum.inl=x := rfl
  simp only [rhsPoly,map_sum,map_mul,eval_X,eval_rename,H,hv,
    Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  change a r k*(eval x (A i j)*(eval x D*v (idx r k) j))=_
  ring

noncomputable def newDen [Fintype R]
    (A : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (r : RowPivot R I N) (e : ColPivot R J N) :
    MvPolynomial (Params P K e) ℂ :=
  rename (liftOld e) D*ParallelAffinePivot.den (matrixPoly (K:=K) A D) r e

noncomputable def basisNum [Fintype R]
    (A : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : B → J → MvPolynomial P ℂ) (r : RowPivot R I N)
    (e : ColPivot R J N) (l : B) (j : J) :
    MvPolynomial (Params P K e) ℂ :=
  rename (liftOld e) (Y l j)*ParallelAffinePivot.den (matrixPoly (K:=K) A D) r e

noncomputable def otherNum [Fintype R] [Fintype J] [∀ r,Fintype (K r)]
    (A : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : B → J → MvPolynomial P ℂ) (idx : ∀ r,K r → B)
    (r : RowPivot R I N) (e : ColPivot R J N) (l : R) (j : J) :
    MvPolynomial (Params P K e) ℂ :=
  rename (liftOld e) D*
    ParallelAffinePivot.numerator (matrixPoly (K:=K) A D)
      (rhsPoly A Y idx) r e l j

/-- All the old basis coordinates and all the actual nonbasis
coordinates are recovered simultaneously with the new denominator.
The rank-N hypothesis is on the actual original A, not on a matrix
of freely chosen new entries. -/
theorem covers [Fintype R] [Fintype I] [Fintype J] [∀ r,Fintype (K r)]
    (A : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : B → J → MvPolynomial P ℂ) (idx : ∀ r,K r → B)
    (x : P → ℂ) (a : ∀ r,K r → ℂ) (v : B → J → ℂ) (y : R → J → ℂ)
    (hD : eval x D ≠ 0) (hv : ∀ l j,eval x (Y l j)=eval x D*v l j)
    (hA : N ≤ Matrix.rank (fun i j => eval x (A i j)))
    (hy : ∀ r,Matrix.mulVec (fun i j => eval x (A i j)) (y r)=
      fun i => ∑ k,a r k*Matrix.mulVec (fun i j => eval x (A i j)) (v (idx r k)) i) :
    ∃ (r : RowPivot R I N) (e : ColPivot R J N),
      let u := pack e x a y
      eval u (newDen (K:=K) A D r e) ≠ 0 ∧
      (∀ l j,eval u (basisNum (K:=K) A D Y r e l j)=
        eval u (newDen (K:=K) A D r e)*v l j) ∧
      (∀ l j,eval u (otherNum A D Y idx r e l j)=
        eval u (newDen (K:=K) A D r e)*y l j) := by
  classical
  let x₁ := coeffPack x a
  have hM (r : R) :
      (fun i j => eval x₁ (matrixPoly A D r i j)) =
        eval x D • ((fun i j => eval x (A i j)) : Matrix I J ℂ) :=
    eval_matrix A D x a r
  have hsys (r : R) : Matrix.mulVec
      (fun i j => eval x₁ (matrixPoly A D r i j)) (y r)=
        fun i => eval x₁ (rhsPoly A Y idx r i) := by
    rw [hM r]
    change Matrix.mulVec (eval x D • ((fun i j => eval x (A i j)) : Matrix I J ℂ)) (y r)=_
    rw [Matrix.smul_mulVec,hy r]
    funext i
    exact (eval_rhs A D Y idx x a v hv r i).symm
  have hrank (r : R) : N ≤ Matrix.rank
      (fun i j => eval x₁ (matrixPoly A D r i j)) := by
    rw [hM r]
    change N ≤ (eval x D • ((fun i j => eval x (A i j)) : Matrix I J ℂ)).rank
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hD)]
    exact hA
  obtain ⟨r,e,hT,hnum⟩ := ParallelAffinePivot.covers
    (k:=fun _ : R => N) (matrixPoly A D) (rhsPoly A Y idx) x₁ y hsys hrank
  let u := pack e x a y
  have hL : u ∘ liftOld e=x := rfl
  have hT' : eval u (ParallelAffinePivot.den (matrixPoly (K:=K) A D) r e) ≠ 0 := hT
  have hnew : eval u (newDen (K:=K) A D r e) ≠ 0 := by
    simp only [newDen,map_mul,eval_rename,hL]
    exact mul_ne_zero hD hT'
  refine ⟨r,e,hnew,?_,?_⟩
  · intro l j
    change eval u (basisNum (K:=K) A D Y r e l j)=
      eval u (newDen (K:=K) A D r e)*v l j
    simp only [basisNum,newDen,map_mul,eval_rename,hL,hv]
    ring
  · intro l j
    change eval u (otherNum A D Y idx r e l j)=
      eval u (newDen (K:=K) A D r e)*y l j
    simp only [otherNum,newDen,map_mul,eval_rename,hL]
    have H := hnum l j
    change eval u (ParallelAffinePivot.numerator (matrixPoly (K:=K) A D)
      (rhsPoly A Y idx) r e l j)=
        eval u (ParallelAffinePivot.den (matrixPoly (K:=K) A D) r e)*y l j at H
    rw [H]
    ring

open scoped Classical in
/-- The old parameter set occurs only once. The count for the
nonbasis labels is precisely their coefficient counts plus
m-N private coordinates per label. -/
theorem param_card [Fintype P] [Fintype R] [Fintype J] [∀ r,Fintype (K r)]
    (e : ColPivot R J N) :
    Nat.card (Params P K e)=
      Fintype.card P+(∑ r,Fintype.card (K r))+
        Fintype.card R*(Fintype.card J-N) := by
  have H := ParallelAffinePivot.param_card (P:=OldParam P K) e
  calc
    Nat.card (Params P K e)=Fintype.card (Params P K e) :=
      Nat.card_eq_fintype_card
    _ = Fintype.card (OldParam P K)+∑ _ : R,(Fintype.card J-N) := H
    _ = _ := by simp [OldParam,Fintype.card_sum,Fintype.card_sigma]

#print axioms eval_matrix
#print axioms eval_rhs
#print axioms covers
#print axioms param_card

end ResearchVerification.Friedland.SquareH2.GroupNonbasisPivot
