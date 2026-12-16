import ContactPair

namespace RectangularH3.Contact
open scoped Matrix
variable {K : Type*} [Field K]

abbrev SquareAxis (n : ℕ) := Fin (n+1) ⊕ Bool
abbrev SquareRows (n : ℕ) := SquareAxis n ⊕ (Fin n ⊕ (Bool ⊕ Unit))

def squareColor {n : ℕ} (i : Fin (n+1)) : Bool := decide (i.val % 2 = 1)

theorem squareColor_succ {n : ℕ} (i : Fin n) :
    squareColor i.succ = !squareColor i.castSucc := by
  unfold squareColor
  simp only [Fin.val_succ,Fin.val_castSucc]
  by_cases h : i.val % 2 = 1 <;> simp [h] <;> omega

def squarePlacement {n : ℕ} : SquareRows n → SquareAxis n × Bool
  | .inl (.inl i) => (.inl i,squareColor i)
  | .inl (.inr b) => (.inr b,b)
  | .inr (.inl i) => (.inl i.succ,squareColor i.castSucc)
  | .inr (.inr (.inl b)) => (.inr (!b),b)
  | .inr (.inr (.inr _)) => (.inl 0,true)

/-- The last two retained labels are one parallel pair, separated from
the chain by the unique waste label. Diagnostic fills the first axis. -/
theorem squarePlacement_surjective (n : ℕ) :
    Function.Surjective (@squarePlacement n) := by
  rintro ⟨i,b⟩
  rcases i with i|c
  · by_cases hb : b = squareColor i
    · exact ⟨.inl (.inl i),by simp [squarePlacement,hb]⟩
    · refine Fin.cases ?_ (fun j hj => ?_) i hb
      · intro hz
        have hb' : b = true := by cases b <;> simp_all [squareColor]
        exact ⟨.inr (.inr (.inr ())),by simp [squarePlacement,hb']⟩
      · have ht : b = squareColor j.castSucc := by
          rw [squareColor_succ] at hj
          cases b <;> cases h : squareColor j.castSucc <;> simp_all
        exact ⟨.inr (.inl j),by simp [squarePlacement,ht]⟩
  · by_cases h : b = c
    · exact ⟨.inl (.inr c),by simp [squarePlacement,h]⟩
    · have he : (!b) = c := by cases b <;> cases c <;> simp_all
      exact ⟨.inr (.inr (.inl b)),Prod.ext (congrArg Sum.inr he) rfl⟩

/-- Ordinary rows, assigned active rows, and one augmented diagnostic
in the two-slot minor witness. The changed waste row is handled separately. -/
def squareLimitMatrix (n : ℕ) : Matrix (SquareAxis n × Bool) (SquareRows n) K :=
  fun target col => if target = squarePlacement col then 1 else 0

theorem squareLimitMatrix_surjective (n : ℕ) :
    Function.Surjective (squareLimitMatrix (K := K) n).mulVec := by
  apply surjective_of_basis_columns
  intro i
  obtain ⟨j,rfl⟩ := squarePlacement_surjective n i
  exact ⟨j,fun _ => rfl⟩

#print axioms squareLimitMatrix_surjective

def wasteIndex (n : ℕ) : SquareRows n := .inl (.inl (Fin.last n))
def wasteCorrection (n : ℕ) : SquareAxis n × Bool :=
  (.inr false, squareColor (Fin.last n))

def squareActualMatrix (n : ℕ) : Matrix (SquareAxis n × Bool) (SquareRows n) K :=
  fun target col => squareLimitMatrix n target col -
    (if col = wasteIndex n ∧ target = wasteCorrection n then 1 else 0)

/-- The elementary row correction is already present in the terminal
parallel pair. Its removal costs no derivative or diagnostic row. -/
theorem squareActualMatrix_surjective (n : ℕ) :
    Function.Surjective (squareActualMatrix (K := K) n).mulVec := by
  classical
  let w := wasteIndex n
  let c := squareColor (Fin.last n)
  let j : SquareRows n := if c then .inr (.inr (.inl true)) else .inl (.inr false)
  have hj : j ≠ w := by cases h : c <;> simp [j,w,wasteIndex,h]
  have hj' : squarePlacement j = wasteCorrection n := by
    cases h : c <;> simp [j,c,wasteCorrection,squarePlacement,h]
  let N : Matrix (SquareRows n) (SquareRows n) K :=
    fun i k => (if i = k then 1 else 0) + (if k = w ∧ i = j then 1 else 0)
  have he : squareActualMatrix n * N = squareLimitMatrix (K := K) n := by
    ext a k
    change (∑ i, squareActualMatrix n a i * N i k) = _
    by_cases hk : k = w
    · subst k
      simp [N,mul_add,mul_ite,Finset.sum_add_distrib,
        squareActualMatrix,squareLimitMatrix,hj,hj',w]
    · simp [N,mul_ite,
        squareActualMatrix,hk,w]
  intro x
  obtain ⟨y,hy⟩ := squareLimitMatrix_surjective (K := K) n x
  exact ⟨N.mulVec y,by rw [Matrix.mulVec_mulVec,he,hy]⟩

#print axioms squareActualMatrix_surjective

/-- Project both slot colors to one scalar. The ordinary rows alone
then form a full basis; the same terminal axis removes the waste skew. -/
def squarePrivateMatrix (n : ℕ) : Matrix (SquareAxis n) (SquareAxis n) K :=
  fun a i => (if a = i then 1 else 0) -
    (if i = .inl (Fin.last n) ∧ a = .inr false then 1 else 0)

theorem squarePrivateMatrix_surjective (n : ℕ) :
    Function.Surjective (squarePrivateMatrix (K := K) n).mulVec := by
  classical
  let w : SquareAxis n := .inl (Fin.last n)
  let j : SquareAxis n := .inr false
  have hj : j ≠ w := by simp [j,w]
  let N : Matrix (SquareAxis n) (SquareAxis n) K :=
    fun i k => (if i = k then 1 else 0) + (if k = w ∧ i = j then 1 else 0)
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨N,?_⟩
  ext a k
  change (∑ i, squarePrivateMatrix n a i * N i k) = _
  rw [Matrix.one_apply]
  by_cases hk : k = w
  · subst k
    simp [N,mul_add,mul_ite,Finset.sum_add_distrib,squarePrivateMatrix,w,j]
  · simp [N,mul_ite,squarePrivateMatrix,hk,w]

#print axioms squarePrivateMatrix_surjective
end RectangularH3.Contact
