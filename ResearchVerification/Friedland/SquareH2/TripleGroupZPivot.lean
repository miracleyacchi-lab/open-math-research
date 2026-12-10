import ResearchVerification.Friedland.SquareH2.TripleGroupYPivot
import ResearchVerification.Friedland.SquareH2.TripleGroupZRank
import ResearchVerification.Friedland.SquareH2.ParallelAffinePivot

/-! Actual final z recovery in a three-plane outgoing group.
The y chart has one common denominator; the actual final z row
ranks are selected before choosing their minors. The previously
paid y defect is exactly the shortfall in these ranks.
-/

namespace ResearchVerification.Friedland.SquareH2.TripleGroupZPivot

open MvPolynomial Matrix TripleGroupRelations TripleGroupZRank
open scoped BigOperators

variable {P I J : Type} {g : ℕ}

abbrev Family (P I J : Type) := TripleGroupYPivot.Family P I J

def Incident [Fintype I] [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (z : Fin g → I → ℂ) : Prop :=
  (∀ t i,dotProduct (row F y (t,0)) (z i)=0) ∧
    (∀ i (l : Fin 3),dotProduct (row F y (i,l)) (z i)=0)

theorem kernel [Fintype I] [Fintype J] (F : Fin 3 → Matrix I J ℂ)
    (y : Fin g → J → ℂ) (z : Fin g → I → ℂ)
    (h : Incident F y z) (i : Fin g) :
    (finalRows F y i).mulVec (z i)=0 := by
  funext a
  rcases a with t|l
  · exact h.1 t i
  · exact h.2 i ⟨l.val+1,by omega⟩

noncomputable def rowsPoly [Fintype J]
    (F : Family P I J) (Y : Fin g → J → MvPolynomial P ℂ)
    (i : Fin g) (a : Row g) (j : I) : MvPolynomial P ℂ :=
  ∑ k,F (finalRef i a).2 j k*Y (finalRef i a).1 k

theorem eval_rows [Fintype J]
    (F : Family P I J) (D : MvPolynomial P ℂ)
    (Y : Fin g → J → MvPolynomial P ℂ)
    (x : P → ℂ) (y : Fin g → J → ℂ)
    (hY : ∀ l j,eval x (Y l j)=eval x D*y l j) (i : Fin g) :
    (fun a j => eval x (rowsPoly F Y i a j))=
      eval x D • finalRows (TripleGroupYPivot.evalFamily F x) y i := by
  funext a j
  change eval x (∑ k,F (finalRef i a).2 j k*Y (finalRef i a).1 k)=
    eval x D*(∑ k,eval x (F (finalRef i a).2 j k)*y (finalRef i a).1 k)
  simp only [map_sum,map_mul,hY,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

abbrev RowPivot (k : Fin g → ℕ) := ∀ i,Fin (k i) ↪ Row g
abbrev ColPivot (I : Type) (k : Fin g → ℕ) := ∀ i,Fin (k i) ↪ I
abbrev Params (P : Type) {k : Fin g → ℕ} (c : ColPivot I k) :=
  ParallelAffinePivot.Params P c

noncomputable def den [Fintype J] {k : Fin g → ℕ}
    (F : Family P I J) (D : MvPolynomial P ℂ)
    (Y : Fin g → J → MvPolynomial P ℂ) (r : RowPivot k) (c : ColPivot I k) :
    MvPolynomial (Params P c) ℂ :=
  rename Sum.inl D*ParallelAffinePivot.den (rowsPoly F Y) r c

noncomputable def yNum [Fintype J] {k : Fin g → ℕ}
    (F : Family P I J) (Y : Fin g → J → MvPolynomial P ℂ)
    (r : RowPivot k) (c : ColPivot I k) (i : Fin g) (j : J) :
    MvPolynomial (Params P c) ℂ :=
  rename Sum.inl (Y i j)*ParallelAffinePivot.den (rowsPoly F Y) r c

noncomputable def zNum [Fintype I] [Fintype J] {k : Fin g → ℕ}
    (F : Family P I J) (D : MvPolynomial P ℂ)
    (Y : Fin g → J → MvPolynomial P ℂ) (r : RowPivot k) (c : ColPivot I k)
    (i : Fin g) (j : I) : MvPolynomial (Params P c) ℂ :=
  rename Sum.inl D*ParallelAffinePivot.numerator (rowsPoly F Y)
    (fun _ _ => 0) r c i j

/-- Recover all original y and z coordinates and preserve the
specialization on P. No more than n-k_i z variables are introduced. -/
theorem covers [Fintype I] [Fintype J]
    (F : Family P I J) (D : MvPolynomial P ℂ)
    (Y : Fin g → J → MvPolynomial P ℂ)
    (x : P → ℂ) (y : Fin g → J → ℂ) (z : Fin g → I → ℂ)
    (hD : eval x D ≠ 0) (hY : ∀ l j,eval x (Y l j)=eval x D*y l j)
    (k : Fin g → ℕ)
    (hk : ∀ i,k i ≤ (finalRows (TripleGroupYPivot.evalFamily F x) y i).rank)
    (hi : Incident (TripleGroupYPivot.evalFamily F x) y z) :
    ∃ (r : RowPivot k) (c : ColPivot I k),
      let u := ParallelAffinePivot.pack c x z
      eval u (den F D Y r c) ≠ 0 ∧
      (∀ l j,eval u (yNum F Y r c l j)=eval u (den F D Y r c)*y l j) ∧
      (∀ l j,eval u (zNum F D Y r c l j)=eval u (den F D Y r c)*z l j) := by
  classical
  have hm (i : Fin g) : (fun a j => eval x (rowsPoly F Y i a j))=
      eval x D • finalRows (TripleGroupYPivot.evalFamily F x) y i :=
    eval_rows F D Y x y hY i
  have hker (i : Fin g) : Matrix.mulVec
      (fun a j => eval x (rowsPoly F Y i a j)) (z i)=
      fun _ : Row g => eval x (0 : MvPolynomial P ℂ) := by
    rw [hm i,Matrix.smul_mulVec,kernel _ y z hi i,smul_zero]
    funext a
    exact (map_zero (eval x)).symm
  have hrank (i : Fin g) : k i ≤ Matrix.rank
      (fun a j => eval x (rowsPoly F Y i a j)) := by
    rw [hm i,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hD)]
    exact hk i
  obtain ⟨r,c,hT,hN⟩ := ParallelAffinePivot.covers (k:=k)
    (rowsPoly F Y) (fun _ _ => 0) x z hker hrank
  let u := ParallelAffinePivot.pack c x z
  have hL : u ∘ Sum.inl=x := rfl
  have hD' : eval u (den F D Y r c) ≠ 0 := by
    simp only [den,map_mul,eval_rename,hL]
    exact mul_ne_zero hD hT
  refine ⟨r,c,hD',?_,?_⟩
  · intro l j
    change eval u (yNum F Y r c l j)=eval u (den F D Y r c)*y l j
    simp only [yNum,den,map_mul,eval_rename,hL,hY]
    ring
  · intro l j
    change eval u (zNum F D Y r c l j)=eval u (den F D Y r c)*z l j
    simp only [zNum,den,map_mul,eval_rename,hL]
    rw [hN l j]
    ring

open scoped Classical in
theorem param_card [Fintype P] [Fintype I] {k : Fin g → ℕ}
    (c : ColPivot I k) :
    Nat.card (Params P c)=Fintype.card P+
      ∑ i : Fin g,(Fintype.card I-k i) := by
  have H := ParallelAffinePivot.param_card (P:=P) c
  simpa only [← Nat.card_eq_fintype_card] using H

#print axioms kernel
#print axioms covers
#print axioms param_card

end ResearchVerification.Friedland.SquareH2.TripleGroupZPivot
