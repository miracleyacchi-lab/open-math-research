import ResearchVerification.Friedland.MultiRadialSelection

/-! Actual one-pair polynomial numerators with a common denominator.
The deficient branch first solves for y using an actual missing-row
relation, then solves for z using the genuine reconstructed y.
All second-stage row entries are multiplied by the first denominator.
The chart adds no inverse-matrix entries as independent variables. -/

namespace ResearchVerification.Friedland.MultiRadialPairCharts

open MvPolynomial
open scoped BigOperators

variable {P J C : Type} {d : ℕ}

abbrev Family (P J C : Type) (d : ℕ) :=
  Fin d → J → C → MvPolynomial P ℂ

noncomputable def evalFamily (F : Family P J C d) (x : P → ℂ) :=
  fun l a b => eval x (F l a b)

/-- The two factors of one pair are encoded on a single domain.
Every recovered coordinate has the SAME nonzero denominator. -/
structure PairChart (Q J C : Type) where
  den : MvPolynomial Q ℂ
  num : J ⊕ C → MvPolynomial Q ℂ

def Recovers (K : PairChart P J C) (u : P → ℂ)
    (y : J → ℂ) (z : C → ℂ) : Prop :=
  eval u K.den ≠ 0 ∧
    ∀ w,eval u (K.num w)=eval u K.den*Sum.elim y z w

abbrev FullParam (P J : Type) (e : Fin d ↪ C) :=
  KernelPivotChart.Param (P ⊕ J) e

noncomputable def fullRows [Fintype J] (F : Family P J C d)
    (l : Fin d) (b : C) : MvPolynomial (P ⊕ J) ℂ :=
  ∑ a,rename Sum.inl (F l a b)*X (.inr a)

theorem fullRows_eval [Fintype J] (F : Family P J C d)
    (x : P → ℂ) (y : J → ℂ) :
    (fun l b => eval (Sum.elim x y) (fullRows F l b)) =
      MultiRadialSelection.rows (evalFamily F x) y := by
  funext l b
  have H : Sum.elim x y ∘ Sum.inl=x := rfl
  simp [fullRows,evalFamily,MultiRadialSelection.rows,eval_rename,H]

noncomputable def fullChart [Fintype J] [Fintype C]
    (F : Family P J C d) (r : Fin d ↪ Fin d) (e : Fin d ↪ C) :
    PairChart (FullParam P J e) J C where
  den := KernelPivotChart.den (fullRows F) r e
  num := fun w => match w with
    | .inl a => KernelPivotChart.den (fullRows F) r e*X (.inl (.inr a))
    | .inr b => KernelPivotChart.numerator (fullRows F) r e b

/-- The full-row-rank branch uses all y coordinates and only the
unselected z coordinates. -/
theorem full_recovers [Fintype J] [Fintype C]
    (F : Family P J C d) (x : P → ℂ) (y : J → ℂ) (z : C → ℂ)
    (r : Fin d ↪ Fin d) (e : Fin d ↪ C)
    (hz : (MultiRadialSelection.rows (evalFamily F x) y).mulVec z=0)
    (hp : ((MultiRadialSelection.rows (evalFamily F x) y).submatrix r e).det ≠ 0) :
    ∃ u : FullParam P J e → ℂ,
      (∀ p : P,u (.inl (.inl p))=x p) ∧ Recovers (fullChart F r e) u y z := by
  let v := Sum.elim x y
  have hR : (fun l b => eval v (fullRows F l b))=
      MultiRadialSelection.rows (evalFamily F x) y := fullRows_eval F x y
  have hker : Matrix.mulVec (fun l b => eval v (fullRows F l b)) z=0 := by
    rw [hR]
    exact hz
  have hdet : Matrix.det (fun i j : Fin d => eval v (fullRows F (r i) (e j))) ≠ 0 := by
    change (Matrix.submatrix (fun l b => eval v (fullRows F l b)) r e).det ≠ 0
    rw [hR]
    exact hp
  obtain ⟨hD,hN⟩ := KernelPivotChart.numerator_recovers (fullRows F) r e v z hker hdet
  refine ⟨KernelPivotChart.pack e v z,fun _ => rfl,hD,?_⟩
  rintro (a|b)
  · simp [fullChart,KernelPivotChart.pack,v]
  · exact hN b

abbrev YParam (P : Type) {j : ℕ} (eY : Fin d ↪ J) :=
  KernelPivotChart.Param (P ⊕ Fin j) eY

abbrev DefParam (P : Type) {j : ℕ} (eY : Fin d ↪ J) (eZ : Fin j ↪ C) :=
  KernelPivotChart.Param (YParam (j:=j) P eY) eZ

noncomputable def missingPoly {j : ℕ} (F : Family P J C d)
    (e : Fin j ↪ Fin d) (k : Fin d) (b : C) (a : J) :
    MvPolynomial (P ⊕ Fin j) ℂ :=
  rename Sum.inl (F k a b)-
    ∑ i,X (.inr i)*rename Sum.inl (F (e i) a b)

theorem missingPoly_eval {j : ℕ} (F : Family P J C d)
    (e : Fin j ↪ Fin d) (k : Fin d) (x : P → ℂ) (lambda : Fin j → ℂ) :
    (fun b a => eval (Sum.elim x lambda) (missingPoly F e k b a)) =
      MultiRadialSelection.missingMatrix (evalFamily F x) e k lambda := by
  funext b a
  have H : Sum.elim x lambda ∘ Sum.inl=x := rfl
  simp [missingPoly,evalFamily,MultiRadialSelection.missingMatrix,eval_rename,H]

/-- Clear the first pivot determinant in every row used by the
second pivot. The coefficients are polynomial in the same parameters. -/
noncomputable def scaledRows [Fintype J] {j : ℕ} (F : Family P J C d)
    (e : Fin j ↪ Fin d) (k : Fin d) (rY : Fin d ↪ C) (eY : Fin d ↪ J)
    (l : Fin d) (b : C) : MvPolynomial (YParam (j:=j) P eY) ℂ :=
  ∑ a,rename (fun p => Sum.inl (Sum.inl p)) (F l a b)*
    KernelPivotChart.numerator (missingPoly F e k) rY eY a

theorem scaledRows_eval [Fintype J] {j : ℕ} (F : Family P J C d)
    (e : Fin j ↪ Fin d) (k : Fin d) (rY : Fin d ↪ C) (eY : Fin d ↪ J)
    (x : P → ℂ) (lambda : Fin j → ℂ) (y : J → ℂ)
    (hN : ∀ a,eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
      (KernelPivotChart.numerator (missingPoly F e k) rY eY a)=
        eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
          (KernelPivotChart.den (missingPoly F e k) rY eY)*y a) :
    (fun l b => eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
      (scaledRows F e k rY eY l b)) =
      eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
        (KernelPivotChart.den (missingPoly F e k) rY eY) •
        MultiRadialSelection.rows (evalFamily F x) y := by
  funext l b
  have H : KernelPivotChart.pack eY (Sum.elim x lambda) y ∘
      (fun p => Sum.inl (Sum.inl p))=x := rfl
  change eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
      (scaledRows F e k rY eY l b)=
    eval (KernelPivotChart.pack eY (Sum.elim x lambda) y)
      (KernelPivotChart.den (missingPoly F e k) rY eY)*
      (∑ a,eval x (F l a b)*y a)
  simp only [scaledRows,map_sum,map_mul,eval_rename,H,hN]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

noncomputable def deficientChart [Fintype J] [Fintype C] {j : ℕ}
    (F : Family P J C d) (e : Fin j ↪ Fin d) (k : Fin d)
    (rY : Fin d ↪ C) (eY : Fin d ↪ J)
    (rZ : Fin j ↪ Fin d) (eZ : Fin j ↪ C) :
    PairChart (DefParam P eY eZ) J C :=
  let DY := KernelPivotChart.den (missingPoly F e k) rY eY
  let DZ := KernelPivotChart.den (scaledRows F e k rY eY) rZ eZ
  { den := rename Sum.inl DY*DZ
    num := fun w => match w with
      | .inl a => rename Sum.inl
          (KernelPivotChart.numerator (missingPoly F e k) rY eY a)*DZ
      | .inr b => rename Sum.inl DY*
          KernelPivotChart.numerator (scaledRows F e k rY eY) rZ eZ b }

/-- Recover the original y and z, using the two actual pivots.
The second pivot remains nonzero after multiplication of its entries
by the nonzero first determinant. -/
theorem deficient_recovers [Fintype J] [Fintype C] {j : ℕ}
    (F : Family P J C d) (e : Fin j ↪ Fin d) (k : Fin d)
    (x : P → ℂ) (lambda : Fin j → ℂ) (y : J → ℂ) (z : C → ℂ)
    (rY : Fin d ↪ C) (eY : Fin d ↪ J)
    (rZ : Fin j ↪ Fin d) (eZ : Fin j ↪ C)
    (hy : (MultiRadialSelection.missingMatrix (evalFamily F x) e k lambda).mulVec y=0)
    (hY : ((MultiRadialSelection.missingMatrix (evalFamily F x) e k lambda).submatrix rY eY).det ≠ 0)
    (hz : (MultiRadialSelection.rows (evalFamily F x) y).mulVec z=0)
    (hZ : ((MultiRadialSelection.rows (evalFamily F x) y).submatrix rZ eZ).det ≠ 0) :
    ∃ u : DefParam P eY eZ → ℂ,
      (∀ p : P,u (.inl (.inl (.inl p)))=x p) ∧
        Recovers (deficientChart F e k rY eY rZ eZ) u y z := by
  let v := Sum.elim x lambda
  let w := KernelPivotChart.pack eY v y
  let DY := KernelPivotChart.den (missingPoly F e k) rY eY
  have hM : (fun b a => eval v (missingPoly F e k b a))=
      MultiRadialSelection.missingMatrix (evalFamily F x) e k lambda :=
    missingPoly_eval F e k x lambda
  have hkerY : Matrix.mulVec (fun b a => eval v (missingPoly F e k b a)) y=0 := by
    rw [hM]
    exact hy
  have hdetY : Matrix.det (fun i l : Fin d => eval v (missingPoly F e k (rY i) (eY l))) ≠ 0 := by
    change (Matrix.submatrix (fun b a => eval v (missingPoly F e k b a)) rY eY).det ≠ 0
    rw [hM]
    exact hY
  obtain ⟨hdY,hnY⟩ := KernelPivotChart.numerator_recovers (missingPoly F e k) rY eY v y hkerY hdetY
  have hR : (fun l b => eval w (scaledRows F e k rY eY l b))=
      eval w DY • MultiRadialSelection.rows (evalFamily F x) y :=
    scaledRows_eval F e k rY eY x lambda y hnY
  have hkerZ : Matrix.mulVec (fun l b => eval w (scaledRows F e k rY eY l b)) z=0 := by
    rw [hR,Matrix.smul_mulVec,hz,smul_zero]
  have hdetZ : Matrix.det (fun i l : Fin j => eval w (scaledRows F e k rY eY (rZ i) (eZ l))) ≠ 0 := by
    have H : (fun i l : Fin j => eval w (scaledRows F e k rY eY (rZ i) (eZ l)))=
        eval w DY • (MultiRadialSelection.rows (evalFamily F x) y).submatrix rZ eZ := by
      funext i l
      exact congrFun (congrFun hR (rZ i)) (eZ l)
    rw [H,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hdY) hZ
  obtain ⟨hdZ,hnZ⟩ := KernelPivotChart.numerator_recovers
    (scaledRows F e k rY eY) rZ eZ w z hkerZ hdetZ
  let u := KernelPivotChart.pack eZ w z
  let DZ := KernelPivotChart.den (scaledRows F e k rY eY) rZ eZ
  have hlift : u ∘ Sum.inl=w := rfl
  have hD : eval u (deficientChart F e k rY eY rZ eZ).den=eval w DY*eval u DZ := by
    simp only [deficientChart,map_mul,eval_rename,hlift,DY,DZ]
  refine ⟨u,fun _ => rfl,?_,?_⟩
  · rw [hD]
    exact mul_ne_zero hdY hdZ
  · rintro (a|b)
    · rw [hD]
      change eval u (rename Sum.inl
        (KernelPivotChart.numerator (missingPoly F e k) rY eY a)*DZ)=
          (eval w DY*eval u DZ)*y a
      rw [map_mul,eval_rename,hlift,hnY]
      ring
    · rw [hD]
      change eval u (rename Sum.inl DY*
        KernelPivotChart.numerator (scaledRows F e k rY eY) rZ eZ b)=
          (eval w DY*eval u DZ)*z b
      rw [map_mul,eval_rename,hlift,hnZ]
      ring

#print axioms full_recovers
#print axioms deficient_recovers

end ResearchVerification.Friedland.MultiRadialPairCharts
