import ProjectedTangent
import ContactOpen
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Matrix.ColumnRowPartitioned

open RectangularH3 Matrix MvPolynomial
namespace RectangularH3.FA2039S
noncomputable section
variable {a b c r : ℕ} {Q : Type*} [Fintype Q]

/-- Actual V24 §7.77 marked first-factor chart, with a genuine next owner. -/
def chartX (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (s : Fin r → ℂ) (v : Fin r → Fin a → ℂ) (δ θ : ℂ) (t : Fin r) (i : Fin a) : ℂ :=
  if i=owner t then 1 else if i=next (owner t) then δ*s t else δ*θ*v t i

/-- The zeroth-order (next-owner) term of the normalized divided column. -/
def div0 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (l u : Q → Fin r) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) :
    Matrix (TensorIndex a b c) Q ℂ := fun p q =>
  if p.1=next (owner (l q)) then y (l q) p.2.1*z (u q) p.2.2 else 0

/-- The genuine outside velocity term (54); identical labels give the
ordinary first-factor arm instead of a division by zero. -/
def div1 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (l u : Q → Fin r) (s : Fin r → ℂ) (v : Fin r → Fin a → ℂ)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) :
    Matrix (TensorIndex a b c) Q ℂ := fun p q =>
  if l q=u q ∨ p.1=owner (l q) ∨ p.1=next (owner (l q)) then 0
  else ((v (l q) p.1-v (u q) p.1)/(s (l q)-s (u q))) * y (l q) p.2.1*z (u q) p.2.2

/-- Coefficients of the *actual* C-arm at l and B-arm at u, or the
actual first-factor arm at coincident labels. -/
def divCoeff (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (l u : Q → Fin r) (s : Fin r → ℂ) (y : Fin r → Fin b → ℂ)
    (z : Fin r → Fin c → ℂ) (δ : ℂ) : Matrix (ArmIndex a b c r) Q ℂ := fun p q =>
  match p.2 with
  | .inl i => if l q=u q ∧ p.1=l q ∧ i=next (owner (l q)) then 1 else 0
  | .inr (.inl j) => if l q≠u q ∧ p.1=u q then -y (l q) j/(δ*(s (l q)-s (u q))) else 0
  | .inr (.inr k) => if l q≠u q ∧ p.1=l q then z (u q) k/(δ*(s (l q)-s (u q))) else 0

/-- The row-by-row identity behind (54), prior to taking any quotient. -/
lemma divided_chart2039 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (s : Fin r → ℂ) (v : Fin r → Fin a → ℂ)
    {l u : Fin r} (same : owner l=owner u) (sep : s l≠s u)
    {δ θ : ℂ} (hd : δ≠0) (i : Fin a) :
    (chartX owner next s v δ θ l i-chartX owner next s v δ θ u i)/(δ*(s l-s u)) =
      if i=owner l then 0 else if i=next (owner l) then 1
      else θ*((v l i-v u i)/(s l-s u)) := by
  have hs : s l-s u≠0 := sub_ne_zero.mpr sep
  unfold chartX
  rw [←same]
  by_cases h : i=owner l
  · simp [h]
  by_cases h' : i=next (owner l)
  · simp only [if_neg h,if_pos h']
    field_simp [hd,hs]
  · simp only [if_neg h,if_neg h']
    field_simp [hd,hs]

omit [Fintype Q] in
/-- Every normalized divided column is in the image of the original
physical tangent matrix for each nonzero δ.  This is an exact algebraic
identity, not an argument assuming independent projected arms. -/
theorem divided_actual2039 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (noFix : ∀ i, next i≠i) (l u : Q → Fin r)
    (same : ∀ q, owner (l q)=owner (u q)) (s : Fin r → ℂ)
    (sep : ∀ q, l q≠u q → s (l q)≠s (u q)) (v : Fin r → Fin a → ℂ)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ)
    (δ θ : ℂ) (hd : δ≠0) :
    tangentMatrix (chartX owner next s v δ θ) y z * divCoeff owner next l u s y z δ =
      div0 owner next l u y z + θ • div1 owner next l u s v y z := by
  classical
  ext p q
  rcases p with ⟨i,j,k⟩
  change (tangentMatrix (chartX owner next s v δ θ) y z).mulVec
      (fun t => divCoeff owner next l u s y z δ t q) (i,j,k) = _
  rw [tangentMatrix_action]
  by_cases h : l q=u q
  · by_cases hi : i=next (owner (u q))
    · simp [divCoeff,h,div0,div1,hi,ite_mul]
    · simp [divCoeff,h,div0,div1,hi]
  · have eq : (∑ t : Fin r, (
          divCoeff owner next l u s y z δ (t,.inl i) q * (y t j*z t k) +
          chartX owner next s v δ θ t i *
            (divCoeff owner next l u s y z δ (t,.inr (.inl j)) q*z t k) +
          chartX owner next s v δ θ t i *
            (y t j*divCoeff owner next l u s y z δ (t,.inr (.inr k)) q))) =
        ((chartX owner next s v δ θ (l q) i-chartX owner next s v δ θ (u q) i)/
          (δ*(s (l q)-s (u q)))) * y (l q) j*z (u q) k := by
      simp [divCoeff,h,Finset.sum_add_distrib,ite_mul,mul_ite,div_eq_mul_inv]
      ring
    rw [eq,divided_chart2039 owner next s v (same q) (sep q h) hd]
    by_cases hi : i=owner (l q)
    · have hn : owner (l q)≠next (owner (l q)) := Ne.symm (noFix _)
      simp [div0,div1,hi,hn]
    by_cases hj : i=next (owner (l q))
    · simp [div0,div1,hj,noFix]
    · simp [div0,div1,h,hi,hj]
      ring

/-- If a full matrix is obtained at δ=0 after adjoining the normalized
columns, its full minor is nonzero polynomially.  Taking any valid
nonzero δ retains actual tangent spanning, by the previous identity. -/
theorem grid_of_divided2039 (owner : Fin r → Fin a) (next : Fin a → Fin a)
    (noFix : ∀ i, next i≠i) (l u : Q → Fin r)
    (same : ∀ q, owner (l q)=owner (u q)) (s : Fin r → ℂ)
    (sep : ∀ q, l q≠u q → s (l q)≠s (u q)) (v : Fin r → Fin a → ℂ)
    (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) (θ : ℂ)
    (h : Function.Surjective ((tangentMatrix (chartX owner next s v 0 θ) y z).fromCols
      (div0 owner next l u y z + θ • div1 owner next l u s v y z)).mulVec) : GridSpan a b c r := by
  classical
  let D := div0 owner next l u y z + θ • div1 owner next l u s v y z
  let Xp (t : Fin r) (i : Fin a) : MvPolynomial Unit ℂ :=
    if i=owner t then 1 else if i=next (owner t) then X ()*C (s t)
    else X ()*C (θ*v t i)
  let Ap : Matrix (TensorIndex a b c) (ArmIndex a b c r ⊕ Q) (MvPolynomial Unit ℂ) :=
    (tangentMatrix Xp (fun t j=>C (y t j)) (fun t k=>C (z t k))).fromCols (D.map C)
  have read (w : Unit → ℂ) : Ap.map (eval w) =
      (tangentMatrix (chartX owner next s v (w ()) θ) y z).fromCols D := by
    have mx : (fun t i=>eval w (Xp t i)) = chartX owner next s v (w ()) θ := by
      funext t i
      unfold Xp chartX
      split
      · simp
      · split <;> simp [mul_assoc]
    ext i (j|j)
    · change ((tangentMatrix Xp (fun t j=>C (y t j)) (fun t k=>C (z t k))).map (eval w)) i j = _
      rw [tangentMatrix_map,mx]
      simp
    · simp [Ap]
  have gen := Contact.generic_surjective Ap ⟨0,by rw [read]; exact h⟩
  have nz : Contact.Generic (fun w:Unit→ℂ => w ()≠0) :=
    ⟨X (),X_ne_zero (),fun w h=>by rwa [eval_X] at h⟩
  obtain ⟨w,sur,ne⟩ := (gen.and nz).nonempty
  rw [read] at sur
  let T := tangentMatrix (chartX owner next s v (w ()) θ) y z
  let R := divCoeff owner next l u s y z (w ())
  have actual : T*R = D := divided_actual2039 owner next noFix l u same s sep v y z (w ()) θ ne
  apply grid_of_complex (complexSpan_of_tangent_matrix (chartX owner next s v (w ()) θ) y z ?_)
  intro q
  obtain ⟨f,hf⟩ := sur q
  change (T.fromCols D).mulVec f=q at hf
  rw [Matrix.fromCols_mulVec,←actual,←Matrix.mulVec_mulVec,←Matrix.mulVec_add] at hf
  exact ⟨_,hf⟩

#print axioms divided_actual2039
#print axioms grid_of_divided2039
end
end RectangularH3.FA2039S
