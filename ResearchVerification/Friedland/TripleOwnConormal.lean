import ResearchVerification.Friedland.PairOwnActual

/-! Literal normalized three-plane own conormal, as in
odd-axis-complete-rank-strata/PROOF.md §5. Each off-diagonal
cell lies on the annihilator of its two actual first factors.
A contraction determines every cell outside its lost secants.
No incidence dimension or genericity assertion is implicit. -/

namespace ResearchVerification.Friedland.TripleOwnConormal

open scoped BigOperators
open GroupedCollisionGlue EvenBorderWitness

abbrev Tensor (I : Type) := Fin 3 × I × I → ℂ

def head {I : Type} (s t : I → ℂ) (i : I) : Fin 3 → ℂ :=
  ![1,s i,t i]

def Conditions {I : Type} (s t : I → ℂ) (F : Tensor I) : Prop :=
  (∀ i l, F (l,i,i)=0) ∧
  (∀ i k, F (0,i,k)+s i*F (1,i,k)+t i*F (2,i,k)=0) ∧
  (∀ j i, F (0,j,i)+s i*F (1,j,i)+t i*F (2,j,i)=0)

section Actual

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def ownY (i : I) : I → ℂ := unit i

theorem eval_units (F : Tensor I) (x : Fin 3 → ℂ) (i j : I) :
    eval3 F x (ownY i) (ownY j)=∑ l,x l*F (l,i,j) := by
  rw [ownY,ownY,OddBorderWitness.eval_second]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  simp [unit,mul_ite]

theorem eval_left (s t : I → ℂ) (F : Tensor I) (i : I) (v : I → ℂ) :
    eval3 F (head s t i) v (ownY i)=
      ∑ j,v j*(F (0,j,i)+s i*F (1,j,i)+t i*F (2,j,i)) := by
  rw [ownY,OddBorderWitness.eval_third,Fin.sum_univ_three]
  simp only [head,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,one_mul]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem eval_right (s t : I → ℂ) (F : Tensor I) (i : I) (w : I → ℂ) :
    eval3 F (head s t i) (ownY i) w=
      ∑ k,w k*(F (0,i,k)+s i*F (1,i,k)+t i*F (2,i,k)) := by
  rw [ownY,OddBorderWitness.eval_second,Fin.sum_univ_three]
  simp only [head,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,one_mul]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- All three original tangent-arm equations, not only a selection
of long-arm tests, are equivalent to the displayed conditions. -/
theorem conditions_iff (s t : I → ℂ) (F : Tensor I) :
    Conditions s t F ↔ Conormal (head s t) ownY ownY F := by
  constructor
  · rintro ⟨hd,hr,hc⟩
    refine ⟨?_,?_,?_⟩
    · intro i x
      rw [eval_units]
      simp [hd]
    · intro i v
      rw [eval_left]
      simp [hc]
    · intro i w
      rw [eval_right]
      simp [hr]
  · rintro ⟨hd,hl,hr⟩
    refine ⟨?_,?_,?_⟩
    · intro i l
      have H := hd i (unit l)
      rw [eval_units] at H
      simpa [unit,ite_mul] using H
    · intro i k
      have H := hr i (unit k)
      rw [eval_right] at H
      simpa [unit,ite_mul] using H
    · intro j i
      have H := hl i (unit j)
      rw [eval_left] at H
      simpa [unit,ite_mul] using H

end Actual

/-- The actual cross product of the two first factors (1,s,t). -/
def line {I : Type} (s t : I → ℂ) (i j : I) : Fin 3 → ℂ :=
  ![s i*t j-s j*t i,t i-t j,s j-s i]

def secantEval {I : Type} (s t : I → ℂ) (x : Fin 3 → ℂ)
    (i j : I) : ℂ :=
  ∑ l,x l*line s t i j l

def contraction {I : Type} (F : Tensor I) (x : Fin 3 → ℂ) : Matrix I I ℂ :=
  fun i j => ∑ l,x l*F (l,i,j)

theorem line_at_left {I : Type} (s t : I → ℂ) (i j : I) :
    secantEval s t (head s t i) i j=0 := by
  simp [secantEval,head,line,Fin.sum_univ_three]
  ring

theorem line_at_right {I : Type} (s t : I → ℂ) (i j : I) :
    secantEval s t (head s t j) i j=0 := by
  simp [secantEval,head,line,Fin.sum_univ_three]
  ring

/-- Denominator-cleared normal form, valid even on degenerate cells.
When s is injective, every distinct off-diagonal cell is uniquely
determined by its last first-axis coordinate. -/
theorem scaled_cell {I : Type} (s t : I → ℂ) (F : Tensor I)
    (hF : Conditions s t F) (i j : I) (l : Fin 3) :
    (s j-s i)*F (l,i,j)=F (2,i,j)*line s t i j l := by
  have hr := hF.2.1 i j
  have hc := hF.2.2 i j
  fin_cases l
  · change (s j-s i)*F (0,i,j)=F (2,i,j)*(s i*t j-s j*t i)
    linear_combination s j*hr-s i*hc
  · change (s j-s i)*F (1,i,j)=F (2,i,j)*(t i-t j)
    linear_combination hc-hr
  · change (s j-s i)*F (2,i,j)=F (2,i,j)*(s j-s i)
    ring

theorem scaled_contraction {I : Type} (s t : I → ℂ) (F : Tensor I)
    (hF : Conditions s t F) (x : Fin 3 → ℂ) (i j : I) :
    (s j-s i)*contraction F x i j=F (2,i,j)*secantEval s t x i j := by
  unfold contraction secantEval
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  calc
    _ = x l*((s j-s i)*F (l,i,j)) := by ring
    _ = x l*(F (2,i,j)*line s t i j l) := by rw [scaled_cell s t F hF i j l]
    _ = _ := by ring

/-- Recover the last coordinate from the contraction whenever the
actual line does not contain x. The zero-denominator cells are kept
as genuine missing coordinates, rather than solved by division by 0. -/
theorem recover_last {I : Type} (s t : I → ℂ) (F : Tensor I)
    (hF : Conditions s t F) (x : Fin 3 → ℂ) (i j : I)
    (h : secantEval s t x i j ≠ 0) :
    F (2,i,j)=((s j-s i)*contraction F x i j)/secantEval s t x i j := by
  apply (eq_div_iff h).mpr
  exact (scaled_contraction s t F hF x i j).symm

theorem determined {I : Type} (s t : I → ℂ)
    (hs : Function.Injective s) (F G : Tensor I)
    (hF : Conditions s t F) (hG : Conditions s t G) (x : Fin 3 → ℂ)
    (hQ : contraction F x=contraction G x)
    (hlost : ∀ i j, i ≠ j → secantEval s t x i j=0 → F (2,i,j)=G (2,i,j)) :
    F=G := by
  funext q
  obtain ⟨l,i,j⟩ := q
  by_cases hij : i=j
  · subst j
    rw [hF.1 i l,hG.1 i l]
  · have hd : s j-s i ≠ 0 := sub_ne_zero.mpr (fun he => hij (hs he).symm)
    have hlast : F (2,i,j)=G (2,i,j) := by
      by_cases hz : secantEval s t x i j=0
      · exact hlost i j hij hz
      · rw [recover_last s t F hF x i j hz,recover_last s t G hG x i j hz,hQ]
    apply mul_left_cancel₀ hd
    rw [scaled_cell s t F hF i j l,scaled_cell s t G hG i j l,hlast]

/-- At a marked direction, the entire marked row and column of the
contraction vanish, as a consequence of the actual long arms. -/
theorem marked_zero {I : Type} (s t : I → ℂ) (F : Tensor I)
    (hF : Conditions s t F) (i : I) :
    (∀ k,contraction F (head s t i) i k=0) ∧
      (∀ j,contraction F (head s t i) j i=0) := by
  constructor
  · intro k
    simpa [contraction,head,Fin.sum_univ_three] using hF.2.1 i k
  · intro j
    simpa [contraction,head,Fin.sum_univ_three] using hF.2.2 j i

/-- The exact lost-cell description for a marked direction, under
the explicit no-three-collinear condition. This isolates the
2(m-1) cells counted in the paper; it does not presume genericity. -/
theorem marked_lost {I : Type} (s t : I → ℂ)
    (hGeneral : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
      secantEval s t (head s t k) i j ≠ 0)
    (i j k : I) (hij : i ≠ j) :
    secantEval s t (head s t k) i j=0 ↔ k=i ∨ k=j := by
  constructor
  · intro hz
    by_contra! hh
    exact hGeneral i j k hij (Ne.symm hh.1) (Ne.symm hh.2) hz
  · rintro (rfl|rfl)
    · exact line_at_left s t i j
    · exact line_at_right s t i j

#print axioms conditions_iff
#print axioms scaled_cell
#print axioms recover_last
#print axioms determined
#print axioms marked_lost

end ResearchVerification.Friedland.TripleOwnConormal
