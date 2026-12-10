import ResearchVerification.Friedland.RankPivotSelection

/-! Rank bound for sequentially selected relations on actual y
labels. A relation at time t uses only y_s with s<=t. If its
diagonal contraction has rank at least p, all bad stages together
have rank at least p times their number. Prove this on the
actual selected square minor, not by assuming independent rows.

This permits replacing sequential rational composition by one
homogeneous pivot recovery on the whole y tuple. -/

namespace ResearchVerification.Friedland.SquareH2.OrderedBlockPivot

open Matrix MvPolynomial
open scoped BigOperators

variable {g p : ℕ} {I J T P : Type}

noncomputable def diagonal (M : Matrix (T × I) (Fin g × J) ℂ)
    (label : T ↪ Fin g) (t : T) : Matrix I J ℂ :=
  fun i j => M (t,i) (label t,j)

/-- Name the diagonal square block as a matrix before inferring its
multiplicative structure. A bare lambda can elaborate to the Pi monoid. -/
def squareBlock (M : Matrix (T × Fin p) (T × Fin p) ℂ) (t : T) :
    Matrix (Fin p) (Fin p) ℂ :=
  fun i j => M (t,i) (t,j)

/-- A block lower triangular square matrix whose actual diagonal
blocks are units has trivial kernel. The order is given by the
injective original time labels. -/
theorem kernel_zero [Fintype T]
    (M : Matrix (T × Fin p) (T × Fin p) ℂ) (label : T ↪ Fin g)
    (hzero : ∀ t s i j,label t < label s → M (t,i) (s,j)=0)
    (hunit : ∀ t,IsUnit (squareBlock M t))
    (v : T × Fin p → ℂ) (hv : M.mulVec v=0) : v=0 := by
  classical
  have H (n : ℕ) : ∀ t : T,(label t).val=n → ∀ i,v (t,i)=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht
      let D := squareBlock M t
      have hD : D.mulVec (fun i => v (t,i))=0 := by
        funext i
        have H₀ := congrFun hv (t,i)
        change (∑ a : T × Fin p,M (t,i) a*v a)=0 at H₀
        rw [Fintype.sum_prod_type,Finset.sum_eq_single t] at H₀
        · exact H₀
        · intro s _ hst
          apply Finset.sum_eq_zero
          intro j _
          rcases lt_or_gt_of_ne (show label s ≠ label t from fun he => hst (label.injective he)) with hlt|hgt
          · have hs : (label s).val < n := by
              change (label s).val < (label t).val at hlt
              omega
            rw [ih (label s).val hs s rfl j,mul_zero]
          · rw [hzero t s i j hgt,zero_mul]
        · simp
      have hinj : Function.Injective D.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr (hunit t)
      have h' : (fun i : Fin p => v (t,i))=0 := hinj (by rw [hD,Matrix.mulVec_zero])
      intro i
      exact congrFun h' i
  funext a
  exact H (label a.1).val a.1 rfl a.2

/-- Independent selection of square minors in the actual diagonal
blocks gives a full rank submatrix of the entire relation matrix.
The other y labels may be arbitrary, including rank-zero stages. -/
theorem rank_bound [Fintype T] [Fintype I] [Fintype J]
    (M : Matrix (T × I) (Fin g × J) ℂ) (label : T ↪ Fin g)
    (hzero : ∀ t s i j,label t < s → M (t,i) (s,j)=0)
    (hdiag : ∀ t,p ≤ (diagonal M label t).rank) :
    Fintype.card T*p ≤ M.rank := by
  classical
  choose r c hd using fun t => RankPivotSelection.exists_minor (diagonal M label t) p (hdiag t)
  let B := M.submatrix (fun a : T × Fin p => (a.1,r a.1 a.2))
    (fun a : T × Fin p => (label a.1,c a.1 a.2))
  have hz : ∀ t s i j,label t < label s → B (t,i) (s,j)=0 := by
    intro t s i j h
    exact hzero t (label s) (r t i) (c s j) h
  have hu (t : T) : IsUnit (squareBlock B t) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    exact isUnit_iff_ne_zero.mpr (hd t)
  have hker (v : T × Fin p → ℂ) (hv : B.mulVec v=0) : v=0 :=
    kernel_zero B label hz hu v hv
  have hinj : Function.Injective B.mulVec := by
    change Function.Injective B.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr hker
  have hdet : B.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det B).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  have hB : B.rank=Fintype.card T*p := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  rw [← hB]
  exact Matrix.rank_submatrix_le _ _ _

/-- The common y pivot eliminates p variables for each selected
bad time; the old relation coefficients remain in P exactly once. -/
theorem recovers [Fintype T] [Fintype I] [Fintype J]
    (A : T × I → Fin g × J → MvPolynomial P ℂ)
    (x : P → ℂ) (label : T ↪ Fin g) (y : Fin g × J → ℂ)
    (hz : ∀ t s i j,label t < s → eval x (A (t,i) (s,j))=0)
    (hd : ∀ t,p ≤ (diagonal (fun a b => eval x (A a b)) label t).rank)
    (hy : Matrix.mulVec (fun a b => eval x (A a b)) y=0) :
    ∃ (r : Fin (Fintype.card T*p) ↪ T × I)
      (c : Fin (Fintype.card T*p) ↪ Fin g × J),
      let u := KernelPivotChart.pack c x y
      eval u (KernelPivotChart.den A r c) ≠ 0 ∧
        ∀ a,eval u (KernelPivotChart.numerator A r c a)=
          eval u (KernelPivotChart.den A r c)*y a := by
  classical
  let M : Matrix (T × I) (Fin g × J) ℂ := fun a b => eval x (A a b)
  obtain ⟨r,c,h⟩ := RankPivotSelection.exists_minor M (Fintype.card T*p)
    (rank_bound M label hz hd)
  obtain ⟨hD,hN⟩ := KernelPivotChart.numerator_recovers A r c x y hy h
  exact ⟨r,c,hD,hN⟩

#print axioms kernel_zero
#print axioms rank_bound
#print axioms recovers

end ResearchVerification.Friedland.SquareH2.OrderedBlockPivot
