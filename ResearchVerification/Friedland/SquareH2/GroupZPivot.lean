import ResearchVerification.Friedland.SquareH2.ParallelAffinePivot

/-! Step 4 of the original sharp pair-group proof.
The z_i equations contain the h actual independent A y_j rows
and one actual B y_i row. For a failed label the selected rank
is h; otherwise it is h+1. All y coordinates are reconstructed
with the same previous denominator and are carried forward
unchanged through the simultaneous selected z pivots. -/

namespace ResearchVerification.Friedland.SquareH2.GroupZPivot

open MvPolynomial Matrix
open scoped BigOperators

variable {P I J L : Type} {h : ℕ}

abbrev Row (h : ℕ) := Fin h ⊕ Unit

noncomputable def count (S : Finset L) (l : L) : ℕ := by
  classical
  exact h+if l ∈ S then 0 else 1

noncomputable def actualRows [Fintype J] (A B : Matrix I J ℂ)
    (e : Fin h ↪ L) (y : L → J → ℂ) (l : L) :
    Matrix (Row h) I ℂ :=
  fun w i => w.elim (fun k => A.mulVec (y (e k)) i)
    (fun _ => B.mulVec (y l) i)

/-- The selected h rows are independent, and the last row
increases rank precisely in the nonfailed branch needed here. -/
theorem rank_bound [Fintype I] [Fintype J]
    (A B : Matrix I J ℂ) (e : Fin h ↪ L) (y : L → J → ℂ)
    (S : Finset L) (l : L)
    (hi : LinearIndependent ℂ (fun k : Fin h => A.mulVec (y (e k))))
    (hgood : l ∉ S → B.mulVec (y l) ∉ Submodule.span ℂ
      (Set.range (fun k : Fin h => A.mulVec (y (e k))))) :
    count (h:=h) S l ≤ (actualRows A B e y l).rank := by
  classical
  let U := Submodule.span ℂ (Set.range (fun k : Fin h => A.mulVec (y (e k))))
  let V := Submodule.span ℂ (Set.range (actualRows A B e y l).row)
  have hU : Module.finrank ℂ U=h := by
    change Module.finrank ℂ (Submodule.span ℂ
      (Set.range (fun k : Fin h => A.mulVec (y (e k)))))=h
    rw [finrank_span_eq_card hi,Fintype.card_fin]
  have huv : U ≤ V := by
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨.inl k,rfl⟩
  have hv : Module.finrank ℂ V=(actualRows A B e y l).rank :=
    (Matrix.rank_eq_finrank_span_row _).symm
  by_cases hs : l ∈ S
  · have hh := Submodule.finrank_mono huv
    rw [hU,hv] at hh
    simpa [count,hs] using hh
  · have hlt : U < V := by
      apply lt_of_le_of_ne huv
      intro he
      apply hgood hs
      change B.mulVec (y l) ∈ U
      rw [he]
      exact Submodule.subset_span ⟨.inr (),rfl⟩
    have hh := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hU,hv] at hh
    simpa [count,hs,Nat.succ_le_iff] using hh

theorem kernel [Fintype I] [Fintype J] (A B : Matrix I J ℂ)
    (e : Fin h ↪ L) (y : L → J → ℂ) (z : L → I → ℂ)
    (hA : ∀ k l,dotProduct (A.mulVec (y (e k))) (z l)=0)
    (hB : ∀ l,dotProduct (B.mulVec (y l)) (z l)=0) (l : L) :
    (actualRows A B e y l).mulVec (z l)=0 := by
  funext w
  rcases w with k|u
  · exact hA k l
  · exact hB l

noncomputable def rowsPoly [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (Y : L → J → MvPolynomial P ℂ)
    (e : Fin h ↪ L) (l : L) (w : Row h) (i : I) :
    MvPolynomial P ℂ :=
  w.elim (fun k => ∑ j,A i j*Y (e k) j)
    (fun _ => ∑ j,B i j*Y l j)

theorem eval_rows [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : L → J → MvPolynomial P ℂ) (e : Fin h ↪ L)
    (x : P → ℂ) (y : L → J → ℂ)
    (hY : ∀ l j,eval x (Y l j)=eval x D*y l j) (l : L) :
    (fun w i => eval x (rowsPoly A B Y e l w i))=
      eval x D • actualRows (fun i j => eval x (A i j))
        (fun i j => eval x (B i j)) e y l := by
  funext w i
  rcases w with k|u
  · change eval x (∑ j,A i j*Y (e k) j)=
      eval x D*(∑ j,eval x (A i j)*y (e k) j)
    simp only [map_sum,map_mul,hY,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · change eval x (∑ j,B i j*Y l j)=
      eval x D*(∑ j,eval x (B i j)*y l j)
    simp only [map_sum,map_mul,hY,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

abbrev RowPivot (S : Finset L) := ∀ l : L,Fin (count (h:=h) S l) ↪ Row h
abbrev ColPivot (I : Type) (S : Finset L) := ∀ l : L,Fin (count (h:=h) S l) ↪ I

abbrev Params (P : Type) (S : Finset L) (c : ColPivot (h:=h) I S) :=
  ParallelAffinePivot.Params P c

noncomputable def den [Fintype L] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : L → J → MvPolynomial P ℂ) (e : Fin h ↪ L) (S : Finset L)
    (r : RowPivot (h:=h) S) (c : ColPivot (h:=h) I S) :
    MvPolynomial (Params P S c) ℂ :=
  rename Sum.inl D*ParallelAffinePivot.den (rowsPoly A B Y e) r c

noncomputable def yNum [Fintype L] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (Y : L → J → MvPolynomial P ℂ)
    (e : Fin h ↪ L) (S : Finset L) (r : RowPivot (h:=h) S)
    (c : ColPivot (h:=h) I S) (l : L) (j : J) :
    MvPolynomial (Params P S c) ℂ :=
  rename Sum.inl (Y l j)*ParallelAffinePivot.den (rowsPoly A B Y e) r c

noncomputable def zNum [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : L → J → MvPolynomial P ℂ) (e : Fin h ↪ L) (S : Finset L)
    (r : RowPivot (h:=h) S) (c : ColPivot (h:=h) I S) (l : L) (i : I) :
    MvPolynomial (Params P S c) ℂ :=
  rename Sum.inl D*ParallelAffinePivot.numerator
    (rowsPoly A B Y e) (fun _ _ => 0) r c l i

/-- The last pivot stage recovers all actual y and z coordinates.
Its new variables are only the unselected z coordinates. -/
theorem covers [Fintype L] [Fintype I] [Fintype J]
    (A B : I → J → MvPolynomial P ℂ) (D : MvPolynomial P ℂ)
    (Y : L → J → MvPolynomial P ℂ) (e : Fin h ↪ L) (S : Finset L)
    (x : P → ℂ) (y : L → J → ℂ) (z : L → I → ℂ)
    (hD : eval x D ≠ 0) (hY : ∀ l j,eval x (Y l j)=eval x D*y l j)
    (hi : LinearIndependent ℂ (fun k : Fin h =>
      Matrix.mulVec (fun i j => eval x (A i j)) (y (e k))))
    (hgood : ∀ l, l ∉ S →
      Matrix.mulVec (fun i j => eval x (B i j)) (y l) ∉
        Submodule.span ℂ (Set.range (fun k : Fin h =>
          Matrix.mulVec (fun i j => eval x (A i j)) (y (e k)))))
    (hA : ∀ k l,dotProduct
      (Matrix.mulVec (fun i j => eval x (A i j)) (y (e k))) (z l)=0)
    (hB : ∀ l,dotProduct
      (Matrix.mulVec (fun i j => eval x (B i j)) (y l)) (z l)=0) :
    ∃ (r : RowPivot (h:=h) S) (c : ColPivot (h:=h) I S),
      let u := ParallelAffinePivot.pack c x z
      eval u (den A B D Y e S r c) ≠ 0 ∧
      (∀ l j,eval u (yNum A B Y e S r c l j)=
        eval u (den A B D Y e S r c)*y l j) ∧
      (∀ l i,eval u (zNum A B D Y e S r c l i)=
        eval u (den A B D Y e S r c)*z l i) := by
  classical
  let A₀ : Matrix I J ℂ := fun i j => eval x (A i j)
  let B₀ : Matrix I J ℂ := fun i j => eval x (B i j)
  have hm (l : L) : (fun w i => eval x (rowsPoly A B Y e l w i))=
      eval x D • actualRows A₀ B₀ e y l := eval_rows A B D Y e x y hY l
  have hker (l : L) : Matrix.mulVec
      (fun w i => eval x (rowsPoly A B Y e l w i)) (z l)=
        (fun _ : Row h => eval x (0 : MvPolynomial P ℂ)) := by
    rw [hm l,Matrix.smul_mulVec,kernel A₀ B₀ e y z hA hB l,smul_zero]
    funext w
    exact (map_zero (eval x)).symm
  have hrank (l : L) : count (h:=h) S l ≤ Matrix.rank
      (fun w i => eval x (rowsPoly A B Y e l w i)) := by
    rw [hm l,Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero hD)]
    exact rank_bound A₀ B₀ e y S l hi (hgood l)
  obtain ⟨r,c,hT,hN⟩ := ParallelAffinePivot.covers (k:=count (h:=h) S)
    (rowsPoly A B Y e) (fun _ _ => 0) x z hker hrank
  let u := ParallelAffinePivot.pack c x z
  have hL : u ∘ Sum.inl=x := rfl
  have hD' : eval u (den A B D Y e S r c) ≠ 0 := by
    simp only [den,map_mul,eval_rename,hL]
    exact mul_ne_zero hD hT
  refine ⟨r,c,hD',?_,?_⟩
  · intro l j
    change eval u (yNum A B Y e S r c l j)=
      eval u (den A B D Y e S r c)*y l j
    simp only [yNum,den,map_mul,eval_rename,hL,hY]
    ring
  · intro l i
    change eval u (zNum A B D Y e S r c l i)=
      eval u (den A B D Y e S r c)*z l i
    simp only [zNum,den,map_mul,eval_rename,hL]
    rw [hN l i]
    ring

open scoped Classical in
theorem param_card [Fintype P] [Fintype L] [Fintype I]
    (S : Finset L) (c : ColPivot (h:=h) I S) :
    Nat.card (Params P S c)=Fintype.card P+
      ∑ l : L,(Fintype.card I-count (h:=h) S l) := by
  have H := ParallelAffinePivot.param_card (P:=P) c
  simpa only [← Nat.card_eq_fintype_card] using H

#print axioms rank_bound
#print axioms kernel
#print axioms covers
#print axioms param_card

end ResearchVerification.Friedland.SquareH2.GroupZPivot
