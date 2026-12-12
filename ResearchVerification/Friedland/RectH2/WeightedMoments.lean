import ResearchVerification.Friedland.RectH2.ExactTarget

/-! RECT-H2, 206ad431 §3.1. Actual weighted Laurent evaluation columns
and the inverse-row selectors. The parameter extra is 1 on the left
(exponents -1,...,3s) and 0 on the right (-1,...,3s-1).
The invertible evaluation-chart existence and the extra stacked-rank
condition are separate obligations, not asserted in this file. -/
namespace ResearchVerification.Friedland.RectH2.WeightedMoments

open Matrix
variable {G N : Type}

abbrev Index (s : G → ℕ) (extra : ℕ) :=
  Σ g : G, Fin (3*s g+1+extra)

abbrev Input (s : G → ℕ) := Σ g : G, Fin (s g)
abbrev Output (s : G → ℕ) := Σ g : G, Fin (s g+1)

/-- Exponent 3a-1, stored with the common shift by one. -/
def rowIndex (s : G → ℕ) (extra : ℕ) (o : Output s) : Index s extra :=
  ⟨o.1,⟨3*o.2.val,by have H := o.2.isLt; omega⟩⟩

/-- Exponent 3a. -/
def colIndex (s : G → ℕ) (extra : ℕ) (i : Input s) : Index s extra :=
  ⟨i.1,⟨3*i.2.val+1,by have H := i.2.isLt; omega⟩⟩

/-- Exponent 3a+1. -/
def oneIndex (s : G → ℕ) (extra : ℕ) (i : Input s) : Index s extra :=
  ⟨i.1,⟨3*i.2.val+2,by have H := i.2.isLt; omega⟩⟩

def low (s : G → ℕ) (i : Input s) : Output s :=
  ⟨i.1,⟨i.2.val,by have H := i.2.isLt; omega⟩⟩

def high (s : G → ℕ) (i : Input s) : Output s :=
  ⟨i.1,⟨i.2.val+1,by have H := i.2.isLt; omega⟩⟩

theorem row_injective (s : G → ℕ) (extra : ℕ) :
    Function.Injective (rowIndex s extra) := by
  rintro ⟨g,a⟩ ⟨h,b⟩ he
  have hg : g=h := congrArg Sigma.fst he
  subst h
  have hn : 3*a.val=3*b.val :=
    congrArg (fun q : Index s extra => q.2.val) he
  have hab : a=b := Fin.ext (by omega)
  subst b
  rfl

theorem row_ne_col (s : G → ℕ) (extra : ℕ) (o : Output s) (i : Input s) :
    rowIndex s extra o ≠ colIndex s extra i := by
  intro h
  have hn : 3*o.2.val=3*i.2.val+1 :=
    congrArg (fun q : Index s extra => q.2.val) h
  omega

theorem row_ne_one (s : G → ℕ) (extra : ℕ) (o : Output s) (i : Input s) :
    rowIndex s extra o ≠ oneIndex s extra i := by
  intro h
  have hn : 3*o.2.val=3*i.2.val+2 :=
    congrArg (fun q : Index s extra => q.2.val) h
  omega

/-- The actual entry alpha_(n,g) x_n^e, e=j.val-1. -/
noncomputable def evaluation (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ) : Matrix N (Index s extra) ℂ :=
  fun n j => alpha n j.1 * (x n)⁻¹ * (x n)^j.2.val

theorem eval_one (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ) (n : N) (i : Input s) :
    x n * evaluation s extra x alpha n (colIndex s extra i) =
      evaluation s extra x alpha n (oneIndex s extra i) := by
  change x n * (alpha n i.1 * (x n)⁻¹ * (x n)^(3*i.2.val+1)) =
    alpha n i.1 * (x n)⁻¹ * (x n)^((3*i.2.val+1)+1)
  rw [pow_succ (x n) (3*i.2.val+1)]
  ring

theorem eval_inverse (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ) (n : N) (i : Input s)
    (hx : x n ≠ 0) :
    (x n)⁻¹ * evaluation s extra x alpha n (colIndex s extra i) =
      evaluation s extra x alpha n (rowIndex s extra (low s i)) := by
  change (x n)⁻¹ * (alpha n i.1 * (x n)⁻¹ * (x n)^(3*i.2.val+1)) =
    alpha n i.1 * (x n)⁻¹ * (x n)^(3*i.2.val)
  rw [pow_succ (x n) (3*i.2.val)]
  field_simp [hx]
  ring

theorem eval_two (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ) (n : N) (i : Input s) :
    (x n)^2 * evaluation s extra x alpha n (colIndex s extra i) =
      evaluation s extra x alpha n (rowIndex s extra (high s i)) := by
  change (x n)^2 * (alpha n i.1 * (x n)⁻¹ * (x n)^(3*i.2.val+1)) =
    alpha n i.1 * (x n)⁻¹ * (x n)^(3*(i.2.val+1))
  rw [show 3*(i.2.val+1)=3*i.2.val+1+2 by omega,
    pow_add (x n) (3*i.2.val+1) 2]
  ring

def projection (s : G → ℕ) (extra : ℕ)
    (V : Matrix (Index s extra) N ℂ) : Matrix (Output s) N ℂ :=
  V.submatrix (rowIndex s extra) id

noncomputable def columns (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ) : Matrix N (Input s) ℂ :=
  (evaluation s extra x alpha).submatrix id (colIndex s extra)

section Moments
variable [Fintype N] [DecidableEq N] [DecidableEq G]

/-- A shift that is an actual column of the same evaluation matrix is
read off exactly by its selected inverse rows. -/
theorem selected_moment (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s extra) N ℂ)
    (hV : V * evaluation s extra x alpha = 1)
    (d : N → ℂ) (c : Input s → Index s extra)
    (hc : ∀ n i, d n * evaluation s extra x alpha n (colIndex s extra i) =
      evaluation s extra x alpha n (c i)) :
    projection s extra V * diagonal d * columns s extra x alpha =
      fun o i => if rowIndex s extra o = c i then 1 else 0 := by
  ext o i
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,projection,columns,Matrix.submatrix_apply,id_eq]
  calc
    _ = ∑ n, V (rowIndex s extra o) n * evaluation s extra x alpha n (c i) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [mul_assoc,hc]
    _ = _ := by
      change (V * evaluation s extra x alpha) (rowIndex s extra o) (c i) = _
      rw [hV,Matrix.one_apply]

omit [DecidableEq N] in
theorem moment_zero (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s extra) N ℂ)
    (hV : V * evaluation s extra x alpha = 1) :
    projection s extra V * columns s extra x alpha = 0 := by
  ext o i
  change (V * evaluation s extra x alpha)
    (rowIndex s extra o) (colIndex s extra i) = 0
  rw [hV,Matrix.one_apply,if_neg (row_ne_col s extra o i)]

theorem moment_one (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s extra) N ℂ)
    (hV : V * evaluation s extra x alpha = 1) :
    projection s extra V * diagonal x * columns s extra x alpha = 0 := by
  rw [selected_moment s extra x alpha V hV x (oneIndex s extra)
    (fun n i => eval_one s extra x alpha n i)]
  ext o i
  simp [row_ne_one s extra o i]

/-- Both consecutive insertion maps are literal coordinate selections.
The same identities read in transpose give the right projection maps. -/
theorem moment_inverse (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s extra) N ℂ)
    (hV : V * evaluation s extra x alpha = 1)
    (hx : ∀ n, x n ≠ 0) :
    projection s extra V * diagonal (fun n => (x n)⁻¹) *
      columns s extra x alpha =
      fun o i => if o = low s i then 1 else 0 := by
  rw [selected_moment s extra x alpha V hV _ (rowIndex s extra ∘ low s)
    (fun n i => eval_inverse s extra x alpha n i (hx n))]
  ext o i
  simp only [Function.comp_apply,(row_injective s extra).eq_iff]

theorem moment_two (s : G → ℕ) (extra : ℕ)
    (x : N → ℂ) (alpha : N → G → ℂ)
    (V : Matrix (Index s extra) N ℂ)
    (hV : V * evaluation s extra x alpha = 1) :
    projection s extra V * diagonal (fun n => (x n)^2) *
      columns s extra x alpha =
      fun o i => if o = high s i then 1 else 0 := by
  rw [selected_moment s extra x alpha V hV _ (rowIndex s extra ∘ high s)
    (fun n i => eval_two s extra x alpha n i)]
  ext o i
  simp only [Function.comp_apply,(row_injective s extra).eq_iff]

end Moments

#print axioms selected_moment
#print axioms moment_zero
#print axioms moment_one
#print axioms moment_inverse
#print axioms moment_two
end ResearchVerification.Friedland.RectH2.WeightedMoments
