import ResearchVerification.Friedland.SquareH2.SimplifiedSubmissionLiteralAdaptedEquations

/-! Both own long arms of a pure factor are removed in the original head
matrix. Unit ⊕ Fin h is the surviving private coordinate followed by the
unchanged core. This is the projection in adapted-factor-border/verify.py. -/
namespace ResearchVerification.Friedland.SquareH2.ProjectedHead

open Matrix LiteralParameterGlue LiteralAdaptedEquations
open scoped BigOperators

variable {K : Type} [Field K] {a q h k : ℕ}

abbrev AxisP (h : ℕ) := Unit ⊕ Fin h

def keep (i : Fin 2) : AxisP h → LA h
  | .inl _ => .inl (1-i)
  | .inr j => .inr j

def cut (i : Fin 2) (y u : LA h → K) : LA h → K :=
  u - (u (.inl i) / y (.inl i)) • y

def project (i : Fin 2) (y u : LA h → K) : AxisP h → K :=
  (cut i y u) ∘ keep i

theorem cut_zero (i : Fin 2) (y u : LA h → K) (hy : y (.inl i) ≠ 0) :
    cut i y u (.inl i) = 0 := by
  simp [cut, div_mul_cancel₀ _ hy]

theorem omit_pivot (i : Fin 2) (w : LA h → K) (hw : w (.inl i)=0) :
    (∑ j, w j) = ∑ j : AxisP h, w (keep i j) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique, keep]
  fin_cases i <;> simp_all

def restrictForm (i j : Fin 2) (M : LA h → LA h → K) :
    AxisP h → AxisP h → K := fun r s => M (keep i r) (keep j s)

theorem eval_project (i j : Fin 2) (M : LA h → LA h → K)
    (y z u v : LA h → K) (hy : y (.inl i) ≠ 0) (hz : z (.inl j) ≠ 0)
    (hr : ∀ r, (∑ l, M r l * z l)=0) (hc : ∀ l, (∑ r, M r l * y r)=0) :
    pairEval (restrictForm i j M) (project i y u) (project j z v) =
      pairEval M u v := by
  let A : Matrix (LA h) (LA h) K := M
  have hA : A.mulVec z=0 := funext hr
  have hB : y ᵥ* A=0 := by
    funext l
    change (∑ r, y r * M r l)=0
    simpa only [mul_comm] using hc l
  have drop_eval : pairEval M (cut i y u) (cut j z v) = pairEval M u v := by
    change cut i y u ⬝ᵥ (A *ᵥ cut j z v) = u ⬝ᵥ (A *ᵥ v)
    unfold cut
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hA, smul_zero, sub_zero,
        sub_dotProduct, smul_dotProduct, Matrix.dotProduct_mulVec y, hB, zero_dotProduct,
        smul_zero, sub_zero]
  rw [← drop_eval]
  unfold pairEval
  rw [omit_pivot i (fun r => cut i y u r * ∑ l, M r l * cut j z v l)
    (by rw [cut_zero i y u hy, zero_mul])]
  apply Finset.sum_congr rfl
  intro r _
  rw [omit_pivot j (fun l => M (keep i r) l * cut j z v l)
    (by rw [cut_zero j z v hz, mul_zero])]
  rfl

theorem eval_unit (M : LA h → LA h → K) (r s : LA h) :
    pairEval M (Pi.single r 1) (Pi.single s 1)=M r s := by
  let A : Matrix (LA h) (LA h) K := M
  change (Pi.single r 1) ⬝ᵥ (A *ᵥ Pi.single s 1)=A r s
  rw [single_one_dotProduct]
  exact dotProduct_single_one (A r) s

theorem projected_injective (i j : Fin 2) (M : LA h → LA h → K)
    (y z : LA h → K) (hy : y (.inl i) ≠ 0) (hz : z (.inl j) ≠ 0)
    (hr : ∀ r, (∑ l, M r l * z l)=0) (hc : ∀ l, (∑ r, M r l * y r)=0)
    (hm : restrictForm i j M=0) : M=0 := by
  funext r s
  rw [← eval_unit M, ← eval_project i j M y z _ _ hy hz hr hc, hm]
  simp [pairEval]

def adapted (D : Data K a q h k) (b : Fin q) (i j : Fin a → Fin 2)
    (v : Fin (nb a h+nc a h) → K) (p : Fin a) :=
  restrictForm (i p) (j p) (transformed D b (formOf v) p)

structure Chart (D : Data K a q h k) (b : Fin q) where
  i : Fin a → Fin 2
  j : Fin a → Fin 2
  U : Matrix (Fin a) (Fin a) K
  left : U * firstMatrix D b=1
  yp : ∀ p, pureY D b p (.inl (i p)) ≠ 0
  zp : ∀ p, pureZ D b p (.inl (j p)) ≠ 0

variable {D : Data K a q h k} {b : Fin q}

def test (C : Chart D b) (p : Fin a) (u w : LA h → K)
    (M : AxisP h → AxisP h → K) : K :=
  pairEval M (project (C.i p) (pureY D b p) u) (project (C.j p) (pureZ D b p) w)

theorem test_actual (C : Chart D b) (v : Fin (nb a h+nc a h) → K)
    (hv : (localMatrix D b).mulVec v=0) (p : Fin a) (u w : LA h → K) :
    test C p u w (adapted D b C.i C.j v p) =
      pairEval (transformed D b (formOf v) p) u w :=
  eval_project _ _ _ _ _ _ _ (C.yp p) (C.zp p) (y_arm D b v hv p) (z_arm D b v hv p)

theorem actual_zero (C : Chart D b) (v : Fin (nb a h+nc a h) → K)
    (hv : (localMatrix D b).mulVec v=0) (hm : adapted D b C.i C.j v=0) : v=0 := by
  have H (p : Fin a) : transformed D b (formOf v) p = 0 :=
    projected_injective _ _ _ _ _ (C.yp p) (C.zp p)
      (y_arm D b v hv p) (z_arm D b v hv p) (congrFun hm p)
  funext r
  obtain ⟨⟨t,s,l⟩,rfl⟩ := (localCode (a:=a) (h:=h)).symm.surjective r
  change formOf v t s l = 0
  rw [restore D b (formOf v) C.U C.left t s l]
  simp [H]

abbrev ShortForm (K : Type) (a h : ℕ) :=
  Fin a → AxisP h → AxisP h → K

def mixed (C : Chart D b) (M : ShortForm K a h) (r : Fin a)
    (u w : LA h → K) : K :=
  ∑ p, C.U r p * test C p u w (M p)

theorem mixed_actual (C : Chart D b) (v : Fin (nb a h+nc a h) → K)
    (hv : (localMatrix D b).mulVec v=0) (r : Fin a) (u w : LA h → K) :
    mixed C (adapted D b C.i C.j v) r u w=pairEval (formOf v r) u w := by
  unfold mixed
  simp_rw [test_actual C v hv]
  unfold pairEval
  have e (s l : LA h) := restore D b (formOf v) C.U C.left r s l
  conv_rhs => simp_rw [e]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Exactly the pure radial rows, four mixed rows per mark, and the
shared core in its original coordinates. No pivot equation is postulated. -/
structure Rows (C : Chart D b) (e : Fin k → Fin a)
    (v : Fin (nc a h) → K) (M : ShortForm K a h) : Prop where
  radial : ∀ p t, t ≠ p → test C p (pureY D b t) (pureZ D b t) (M p)=0
  y : ∀ t (l : Fin 2), mixed C M (e t) (Pi.single (.inl l) 1) (markZ D t)=0
  z : ∀ t (l : Fin 2), mixed C M (e t) (markY D t) (Pi.single (.inl l) 1)=0
  core : ∀ p (r s : Fin h), M p (.inr r) (.inr s) =
    ∑ i, firstMatrix D b p i * v (crCode (i,r,s))

theorem rows_actual (C : Chart D b) (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (v : Fin (nc a h) → K) (z : Fin (nb a h) → K)
    (hv : (localMatrix D b).mulVec (HeadCoreJointLift.localVec v z)=0) :
    Rows C e v (adapted D b C.i C.j (HeadCoreJointLift.localVec v z)) := by
  let w := HeadCoreJointLift.localVec v z
  constructor
  · intro p t _
    rw [test_actual C _ hv]
    exact radial_transformed D b w hv p t
  · intro t l
    rw [mixed_actual C _ hv]
    change Pi.single (Sum.inl l : LA h) (1 : K) ⬝ᵥ
      (fun j => ∑ s,formOf w (e t) j s * markZ D t s)=0
    rw [single_one_dotProduct]
    exact mixed_y_original D b w hv e he t l
  · intro t l
    rw [mixed_actual C _ hv]
    unfold pairEval
    have H (r : LA h) :
        (∑ s, formOf w (e t) r s * (Pi.single (.inl l) (1 : K) : LA h → K) s)
          = formOf w (e t) r (.inl l) :=
      dotProduct_single_one (formOf w (e t) r) (.inl l)
    change (∑ r,markY D t r * (∑ s, formOf w (e t) r s *
      (Pi.single (.inl l) (1 : K) : LA h → K) s))=0
    simp_rw [H]
    simpa only [mul_comm] using mixed_z_original D b w hv e he t l
  · intro p r s
    change (∑ i, firstMatrix D b p i * formOf (HeadCoreJointLift.localVec v z)
      i (.inr r) (.inr s)) = _
    simp_rw [form_core]

theorem joint_of_rows (D : Data K a q h k) (C : ∀ b, Chart D b)
    (e : Fin k → Fin a) (he : CoordinateMarks D e)
    (hred : ∀ (v : Fin (nc a h) → K) (M : Fin q → ShortForm K a h),
      (coreMatrix D).mulVec v=0 → (∀ b, Rows (C b) e v (M b)) →
      v=0 ∧ ∀ b, M b=0) :
    ∀ x, (jointMatrix D).mulVec x=0 → x=0 := by
  apply HeadCoreJointLift.kernel
  intro v z hc hz
  let M := fun b => adapted D b (C b).i (C b).j (HeadCoreJointLift.localVec v (z b))
  obtain ⟨hv,hm⟩ := hred v M hc (fun b => rows_actual (C b) e he v (z b) (hz b))
  refine ⟨hv, ?_⟩
  intro b
  have H := actual_zero (C b) _ (hz b) (hm b)
  funext j
  have Hj := congrFun H (finSumFinEquiv (.inl j))
  simpa [HeadCoreJointLift.localVec] using Hj

local instance primeInstance : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

/-- Run the existing modular lift and common polynomial specialization.
The remaining numerical premise is injectivity of the reduced rows. -/
theorem bounded_of_rows (a m q h k : ℕ) (ha : 2 ≤ a)
    (hm : m=q*2+h) (hr : SquareWidthAnchors.expected a m=q*a+k)
    (A : Data ℤ a q h k)
    (C : ∀ b, Chart (mapData (Int.castRingHom (ZMod 1009)) A) b)
    (e : Fin k → Fin a) (he : CoordinateMarks (mapData (Int.castRingHom (ZMod 1009)) A) e)
    (hred : ∀ (v : Fin (nc a h) → ZMod 1009) (M : Fin q → ShortForm (ZMod 1009) a h),
      (coreMatrix (mapData (Int.castRingHom (ZMod 1009)) A)).mulVec v=0 →
      (∀ b, Rows (C b) e v (M b)) → v=0 ∧ ∀ b, M b=0) :
    SquareWidthAnchors.BoundedSquare a m :=
  bounded_of_modular a m q h k ha hm hr A (joint_of_rows _ C e he hred)

#print axioms eval_project
#print axioms projected_injective
#print axioms test_actual
#print axioms actual_zero
#print axioms mixed_actual
#print axioms rows_actual
#print axioms joint_of_rows
#print axioms bounded_of_rows
end ResearchVerification.Friedland.SquareH2.ProjectedHead
