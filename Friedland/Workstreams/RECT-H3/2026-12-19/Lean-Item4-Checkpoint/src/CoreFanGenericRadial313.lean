import CoreFanLiteralContactSum302
import FortyEightRowMinor
import ContactOpen

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial Module LinearMap RectangularH3.Contact
noncomputable section
variable {a b c r : ℕ}
variable (i : Fin r) (p : Fin a) (q : Fin b)
abbrev OffCell313 (p : Fin a) (q : Fin b) := {j // j ≠ p} × {k // k ≠ q}

def radialTest313 :
    Matrix (OffCell313 p q) ({j : Fin r // j ≠ i}) (P302 a b c r) :=
  Matrix.of fun z j =>
    (X (i,.inl p) * X (j.val,.inl z.1.val) -
      X (i,.inl z.1.val) * X (j.val,.inl p)) *
    (X (i,.inr (.inl q)) * X (j.val,.inr (.inl z.2.val)) -
      X (i,.inr (.inl z.2.val)) * X (j.val,.inr (.inl q)))

def pairTest313 (x : Arm293 a b c r → ℂ) :
    (Fin a × Fin b → ℂ) →ₗ[ℂ] (OffCell313 p q → ℂ) :=
  LinearMap.pi fun z =>
    let m := literalMarkOf294 x
    (m.x i p * m.y i q) • LinearMap.proj (z.1.val,z.2.val) -
      (m.x i z.1.val * m.y i q) • LinearMap.proj (p,z.2.val) -
      (m.x i p * m.y i z.2.val) • LinearMap.proj (z.1.val,q) +
      (m.x i z.1.val * m.y i z.2.val) • LinearMap.proj (p,q)

theorem pair_test_tangent313 (x : Arm293 a b c r → ℂ) (u : PairArm300 a b → ℂ) :
    pairTest313 i p q x (((pairPoly300 i).map (eval x)).mulVecLin u) = 0 := by
  funext z
  simp only [pairTest313,LinearMap.pi_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply,Pi.zero_apply]
  simp_rw [Matrix.mulVecLin_apply,pair_tangent_eval300]
  ring

theorem pair_test_radial313 (x : Arm293 a b c r → ℂ) (j : Fin r) (z : OffCell313 p q) :
    pairTest313 i p q x (literalRadial302 x j) z =
      ((literalMarkOf294 x).x i p * (literalMarkOf294 x).x j z.1.val -
      (literalMarkOf294 x).x i z.1.val * (literalMarkOf294 x).x j p) *
      ((literalMarkOf294 x).y i q * (literalMarkOf294 x).y j z.2.val -
      (literalMarkOf294 x).y i z.2.val * (literalMarkOf294 x).y j q) := by
  simp only [pairTest313,LinearMap.pi_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply,literalRadial302]
  ring

theorem radial_test_seed313 (e : {j : Fin r // j ≠ i} ↪ OffCell313 p q) :
    ∃ x : Arm293 a b c r → ℂ,
      (((radialTest313 (c:=c) i p q).submatrix e _root_.id).map (eval x)).det ≠ 0 := by
  classical
  let A : Fin r → Fin a := fun j => if h : j = i then p else (e ⟨j,h⟩).1.val
  let B : Fin r → Fin b := fun j => if h : j = i then q else (e ⟨j,h⟩).2.val
  let x : Arm293 a b c r → ℂ := fun z =>
    match z.2 with
    | .inl k => if k = A z.1 then 1 else 0
    | .inr (.inl k) => if k = B z.1 then 1 else 0
    | .inr (.inr _) => 0
  refine ⟨x,?_⟩
  have hm : (((radialTest313 (c:=c) i p q).submatrix e _root_.id).map (eval x)) = 1 := by
    ext j k
    have hj : ((e j).1 : Fin a) ≠ p := (e j).1.property
    have hk : ((e j).2 : Fin b) ≠ q := (e j).2.property
    by_cases h : j = k
    · subst k
      simp [radialTest313,Matrix.map_apply,Matrix.submatrix_apply,x,A,B,j.property,hj,hk]
    · have hne : ¬ (((e j).1 : Fin a) = (e k).1.val ∧ ((e j).2 : Fin b) = (e k).2.val) :=
        fun he => h (e.injective (Prod.ext (Subtype.ext he.1) (Subtype.ext he.2)))
      simp only [radialTest313,Matrix.map_apply,Matrix.submatrix_apply,Matrix.of_apply,map_mul,map_sub,eval_X]
      simp [x,A,B,k.property,hj,hk,h,hne, and_comm, ← ite_and]
  rw [hm,Matrix.det_one]
  exact one_ne_zero

#print axioms pair_test_tangent313
#print axioms radial_test_seed313
end
end RectangularH3.FortyEight.SmallWide
