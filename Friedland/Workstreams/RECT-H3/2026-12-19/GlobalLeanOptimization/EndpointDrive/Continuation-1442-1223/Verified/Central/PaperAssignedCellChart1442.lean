import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.LinearCombination

namespace RectangularH3.PaperPencil
open Matrix MvPolynomial

variable {K : Type*} {E H Z G W : Type*}
variable [CommRing K] [Fintype Z] [Fintype W]

/-- The actual graph coordinate equation for one assigned cell.
No second copy of a shared cell is introduced. -/
def paperCellTest1442 (e : H ⊕ Z ≃ E) (f : G ⊕ W ≃ H)
    (B : Z→H→K) (C : W→G→K) (x : E→K) (g : G) : K :=
  (x (e (.inl (f (.inl g))))+∑ z,B z (f (.inl g))*x (e (.inr z)))+
    ∑ w, C w g*(x (e (.inl (f (.inr w))))+∑ z,B z (f (.inr w))*x (e (.inr z)))

/-- Solve exactly that cell's g annihilator coordinates from its
remaining E-g coordinates.  This is polynomial in the original
graph entries and the remaining entries. -/
def paperCellChart1442 (e : H ⊕ Z ≃ E) (f : G ⊕ W ≃ H)
    (B : Z→H→K) (C : W→G→K) (u : Z⊕W→K) (i : E) : K :=
  match e.symm i with
  | .inr z => u (.inl z)
  | .inl h =>
    match f.symm h with
    | .inr w => u (.inr w)
    | .inl g =>
      -(∑ z,B z (f (.inl g))*u (.inl z))-
        ∑ w,C w g*(u (.inr w)+∑ z,B z (f (.inr w))*u (.inl z))

theorem paperCellChart_read1442
    (e : H⊕Z≃E) (f : G⊕W≃H) (B : Z→H→K) (C : W→G→K)
    (x : E→K) (hx : ∀g,paperCellTest1442 e f B C x g=0) :
    paperCellChart1442 e f B C
      (Sum.elim (fun z=>x (e (.inr z))) (fun w=>x (e (.inl (f (.inr w))))))=x := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inr z => simp [paperCellChart1442]
  | inl h =>
    obtain ⟨v,rfl⟩ := f.surjective h
    cases v with
    | inr w => simp [paperCellChart1442]
    | inl g =>
      simp only [paperCellChart1442,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
      have h := hx g
      unfold paperCellTest1442 at h
      linear_combination -h

/-- Graph entries for the common P.  The pivot is always normalized
to identity, and the Plücker tests refer to that same graph. -/
def paperGraphEntry1442 [DecidableEq H] (e : H⊕Z≃E) (B : Z→H→K)
    (i : E) (j : H) : K :=
  match e.symm i with
  | .inl h => if h=j then 1 else 0
  | .inr z => B z j

def paperGraphMinor1442 [Fintype H] [DecidableEq H]
    (e : H⊕Z≃E) (B : Z→H→K) (r : H→E) : K :=
  (Matrix.of (fun i j=>paperGraphEntry1442 e B (r i) j)).det

omit [Fintype Z] in
theorem paperGraphMinor_pivot1442 [Fintype H] [DecidableEq H]
    (e : H⊕Z≃E) (B : Z→H→K) :
    paperGraphMinor1442 e B (fun h=>e (.inl h))=1 := by
  have h : Matrix.of (fun i j=>paperGraphEntry1442 e B (e (.inl i)) j) =
      (1 : Matrix H H K) := by
    ext i j
    simp [paperGraphEntry1442,Matrix.one_apply]
  simp [paperGraphMinor1442,h]

variable {Q : Type*} [Fintype Q]

/-- D0 hyperplanes on the actual normalized Plücker vector each
remove exactly one free coefficient; the pivot may depend on the
chart but the output coefficient space does not. -/
def paperLambdaChart1442 [Fintype H] [DecidableEq H]
    (e : H⊕Z≃E) (B : Z→H→K) (el : Unit⊕Q≃(H→E))
    (u : Q→K) (r : H→E) : K :=
  match el.symm r with
  | .inl _ => -(∑ q,u q*paperGraphMinor1442 e B (el (.inr q)))
  | .inr q => u q

omit [Fintype Z] in
theorem paperLambdaChart_read1442
    [Fintype H] [DecidableEq H] [Fintype E]
    (e : H⊕Z≃E) (B : Z→H→K) (el : Unit⊕Q≃(H→E))
    (hp : el (.inl ())=(fun h=>e (.inl h))) (l : (H→E)→K)
    (hl : ∑ r,l r*paperGraphMinor1442 e B r=0) :
    paperLambdaChart1442 e B el (fun q=>l (el (.inr q)))=l := by
  have he := Fintype.sum_equiv el (fun r=>l (el r)*paperGraphMinor1442 e B (el r))
    (fun r=>l r*paperGraphMinor1442 e B r) (fun _=>rfl)
  rw [hl,Fintype.sum_sum_type] at he
  simp only [Fintype.sum_unique,hp,paperGraphMinor_pivot1442,mul_one] at he
  funext r
  obtain ⟨r,rfl⟩ := el.surjective r
  cases r with
  | inr q => simp [paperLambdaChart1442]
  | inl u =>
    cases u
    simp only [paperLambdaChart1442,Equiv.symm_apply_apply]
    rw [hp]
    linear_combination -he

/-- Polynomial evaluation preserves the physical assigned-cell chart. -/
theorem paperCellChart_eval1442 {S : Type*}
    (e : H⊕Z≃E) (f : G⊕W≃H)
    (B : Z→H→MvPolynomial S K) (C : W→G→MvPolynomial S K)
    (u : Z⊕W→MvPolynomial S K) (v : S→K) (i : E) :
    eval v (paperCellChart1442 e f B C u i)=
      paperCellChart1442 e f (fun z h=>eval v (B z h))
        (fun w g=>eval v (C w g)) (fun i=>eval v (u i)) i := by
  unfold paperCellChart1442
  cases he : e.symm i with
  | inr z => simp
  | inl h =>
    cases hf : f.symm h with
    | inr w => simp [hf]
    | inl g => simp [hf,map_sum]

omit [Fintype Z] in
theorem paperGraphMinor_eval1442 {S : Type*} [Fintype H] [DecidableEq H]
    (e : H⊕Z≃E) (B : Z→H→MvPolynomial S K) (v : S→K) (r : H→E) :
    eval v (paperGraphMinor1442 e B r)=paperGraphMinor1442 e (fun z h=>eval v (B z h)) r := by
  unfold paperGraphMinor1442
  rw [(eval v).map_det]
  congr 1
  ext i j
  change eval v (paperGraphEntry1442 e B (r i) j)=_
  unfold paperGraphEntry1442
  cases he : e.symm (r i) with
  | inr z => simp [he]
  | inl h => by_cases hj : h=j <;> simp [he,hj]

omit [Fintype Z] in
theorem paperLambdaChart_eval1442 {S : Type*} [Fintype H] [DecidableEq H]
    (e : H⊕Z≃E) (B : Z→H→MvPolynomial S K) (el : Unit⊕Q≃(H→E))
    (u : Q→MvPolynomial S K) (v : S→K) (r : H→E) :
    eval v (paperLambdaChart1442 e B el u r)=
      paperLambdaChart1442 e (fun z h=>eval v (B z h)) el (fun i=>eval v (u i)) r := by
  unfold paperLambdaChart1442
  cases he : el.symm r with
  | inr q => simp
  | inl u => simp [map_sum,paperGraphMinor_eval1442]

#print axioms paperCellChart_read1442
#print axioms paperGraphMinor_pivot1442
#print axioms paperLambdaChart_read1442
#print axioms paperCellChart_eval1442
#print axioms paperGraphMinor_eval1442
#print axioms paperLambdaChart_eval1442
end RectangularH3.PaperPencil
