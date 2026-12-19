import CoreFanProjectedKernel299
import CoreFanLiteralRankOpen294

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial
open scoped Matrix
noncomputable section

abbrev PairArm300 (a b : ℕ) := Fin a ⊕ Fin b

def pairPoly300 {a b c r : ℕ} (i : Fin r) :
    Matrix (Fin a × Fin b) (PairArm300 a b) (MvPolynomial (Arm293 a b c r) ℂ) :=
  Matrix.of fun p s => match s with
    | .inl j => if p.1 = j then X (i,.inr (.inl p.2)) else 0
    | .inr j => if p.2 = j then X (i,.inl p.1) else 0

def contactTests300 {a b c r : ℕ} (i : Fin r)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ) :
    Matrix (Fin c) (PairArm300 a b) (MvPolynomial (Arm293 a b c r) ℂ) :=
  (Matrix.of fun k p => f (p,k)) * pairPoly300 i

def hessianPoly300 {a b c r : ℕ} (i : Fin r)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ) :
    Matrix (PairArm300 a b) (PairArm300 a b) (MvPolynomial (Arm293 a b c r) ℂ) :=
  Matrix.of fun s t => match s,t with
    | .inl j, .inr k | .inr k, .inl j =>
      ∑ l : Fin c, f ((j,k),l) * X (i,.inr (.inr l))
    | _,_ => 0

def literalBorder300 {a b c r : ℕ} (i : Fin r)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ) :=
  Matrix.fromBlocks (contactTests300 i f) (0 : Matrix (Fin c) (Fin c) _)
    (hessianPoly300 i f) (-(contactTests300 i f).transpose)

theorem pair_tangent_eval300 {a b c r : ℕ} (i : Fin r) (x : Arm293 a b c r → ℂ)
    (u : PairArm300 a b → ℂ) (p : Fin a × Fin b) :
    ((pairPoly300 (c:=c) i).map (eval x) *ᵥ u) p =
      u (.inl p.1) * (literalMarkOf294 x).y i p.2 +
        (literalMarkOf294 x).x i p.1 * u (.inr p.2) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,Matrix.map_apply,
    pairPoly300,Matrix.of_apply,literalMarkOf294,apply_ite (eval x),map_zero,eval_X,
    ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

theorem literal_border_eval300 {a b c r : ℕ} (i : Fin r)
    (f : Fiber293 a b c → MvPolynomial (Arm293 a b c r) ℂ)
    (x : Arm293 a b c r → ℂ) :
    (literalBorder300 i f).map (eval x) =
      Matrix.fromBlocks ((contactTests300 i f).map (eval x)) 0
        ((hessianPoly300 i f).map (eval x)) (-((contactTests300 i f).map (eval x)).transpose) := by
  ext j k
  cases j <;> cases k <;> simp [literalBorder300,Matrix.map_apply]

def secondFactor300 {a b c r : ℕ} :
    Matrix (Fin b) (PairArm300 a b ⊕ Fin c) (MvPolynomial (Arm293 a b c r) ℂ) :=
  Matrix.of fun j u => match u with
    | .inl (.inr k) => if j = k then 1 else 0
    | _ => 0

theorem second_factor_eval300 {a b c r : ℕ} (x : Arm293 a b c r → ℂ)
    (u : PairArm300 a b ⊕ Fin c → ℂ) (j : Fin b) :
    ((secondFactor300 (a:=a) (b:=b) (c:=c) (r:=r)).map (eval x) *ᵥ u) j = u (.inl (.inr j)) := by
  classical
  simp [secondFactor300,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,apply_ite (eval x),ite_mul]

def contactImagePoly300 {a b c r : ℕ} (i : Fin r) :
    Matrix (Fin a × Fin b) (PairArm300 a b ⊕ Fin c) (MvPolynomial (Arm293 a b c r) ℂ) :=
  Matrix.of fun p u => Sum.elim (pairPoly300 i p) (fun _ => 0) u

theorem contact_image_eval300 {a b c r : ℕ} (i : Fin r) (x : Arm293 a b c r → ℂ)
    (u : PairArm300 a b ⊕ Fin c → ℂ) (p : Fin a × Fin b) :
    ((contactImagePoly300 (c:=c) i).map (eval x) *ᵥ u) p =
      u (.inl (.inl p.1)) * (literalMarkOf294 x).y i p.2 +
        (literalMarkOf294 x).x i p.1 * u (.inl (.inr p.2)) := by
  have h := pair_tangent_eval300 i x (u ∘ Sum.inl) p
  classical
  simpa [contactImagePoly300,Matrix.mulVec,dotProduct,Fintype.sum_sum_type] using h

#print axioms contact_image_eval300
#print axioms second_factor_eval300
#print axioms pair_tangent_eval300
#print axioms literal_border_eval300
end
end RectangularH3.FortyEight.SmallWide
