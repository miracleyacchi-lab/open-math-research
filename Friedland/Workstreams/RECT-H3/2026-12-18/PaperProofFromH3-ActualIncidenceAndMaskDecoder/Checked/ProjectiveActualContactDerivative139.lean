import ProjectiveMovingPairDerivative139

/-! The actual three-arm Jacobian and its contact derivative, before
taking the quotient by the radial span. -/
namespace RectangularH3.Projective
open Matrix
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

abbrev Arms139 (A B C : Type*) := A ⊕ (B ⊕ C)

def actualJacobian139 (x : I → A → K) (y : I → B → K) (z : I → C → K) :
    Matrix (I × Arms139 A B C) ((A × B) × C) K :=
  Matrix.of fun p q =>
    match p.2 with
    | .inl i => if i=q.1.1 then y p.1 q.1.2 * z p.1 q.2 else 0
    | .inr (.inl j) => if j=q.1.2 then x p.1 q.1.1 * z p.1 q.2 else 0
    | .inr (.inr k) => if k=q.2 then x p.1 q.1.1 * y p.1 q.1.2 else 0

omit [Infinite K] [DecidableEq I] in
theorem actualJacobianOut139 (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (u : I × Arms139 A B C → K) (q : (A × B) × C) :
    ((actualJacobian139 x y z).transpose *ᵥ u) q =
      ∑ i, ((u (i,.inl q.1.1) * y i q.1.2 + x i q.1.1 * u (i,.inr (.inl q.1.2))) *
          z i q.2 + x i q.1.1 * y i q.1.2 * u (i,.inr (.inr q.2))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
    actualJacobian139, Matrix.of_apply, Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq I] in
private theorem actualJacobianLineX139
    (x dx : I → A → K) (y : I → B → K) (z : I → C → K) (t : K) :
    actualJacobian139 (x+t • dx) y z = actualJacobian139 x y z +
       t • (actualJacobian139 dx y z - actualJacobian139 0 y z) := by
  ext ⟨i,g⟩ ⟨⟨j,k⟩,l⟩
  rcases g with g | (g|g) <;>
    simp only [actualJacobian139, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
    split_ifs <;> ring

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq I] in
private theorem actualJacobianLineY139
    (x : I → A → K) (y dy : I → B → K) (z : I → C → K) (t : K) :
    actualJacobian139 x (y+t • dy) z = actualJacobian139 x y z +
       t • (actualJacobian139 x dy z - actualJacobian139 x 0 z) := by
  ext ⟨i,g⟩ ⟨⟨j,k⟩,l⟩
  rcases g with g | (g|g) <;>
    simp only [actualJacobian139, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
    split_ifs <;> ring

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq I] in
private theorem actualJacobianLineZ139
    (x : I → A → K) (y : I → B → K) (z dz : I → C → K) (t : K) :
    actualJacobian139 x y (z+t • dz) = actualJacobian139 x y z +
       t • (actualJacobian139 x y dz - actualJacobian139 x y 0) := by
  ext ⟨i,g⟩ ⟨⟨j,k⟩,l⟩
  rcases g with g | (g|g) <;>
    simp only [actualJacobian139, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
    split_ifs <;> ring

def tensorEval139 (f : Matrix ((A × B) × C) Unit K)
    (v : A × B → K) (e : C → K) : K :=
    (fun q : (A × B) × C => v q.1 * e q.2) ⬝ᵥ f.col ()

def pairTangent139 (x : A → K) (y : B → K) (ua : A → K) (ub : B → K) :
    A × B → K := fun j => ua j.1 * y j.2 + x j.1 * ub j.2

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem tensorEval_left_add139 (f : Matrix ((A × B) × C) Unit K)
    (v v' : A × B → K) (e : C → K) :
    tensorEval139 f (v+v') e = tensorEval139 f v e + tensorEval139 f v' e := by
  unfold tensorEval139
  rw [show (fun q : (A × B) × C => (v+v') q.1 * e q.2) =
      (fun q => v q.1 * e q.2) + (fun q => v' q.1 * e q.2) by
      funext q; exact add_mul _ _ _, add_dotProduct]

private def spike139 {D : Type*} (i : I) (g : D → K) : I → D → K :=
  fun j => if j=i then g else 0

omit [Infinite K] in
private theorem deltaZOut139
    (x : I → A → K) (y : I → B → K) (i : I) (e : C → K)
    (u : I × Arms139 A B C → K) :
    (actualJacobian139 x y (spike139 i e) - actualJacobian139 x y 0).transpose *ᵥ u =
       fun q => pairTangent139 (x i) (y i) (fun j => u (i,.inl j))
                           (fun j => u (i,.inr (.inl j))) q.1 * e q.2 := by
  funext q
  rw [Matrix.transpose_sub,Matrix.sub_mulVec]
  change ((actualJacobian139 x y (spike139 i e)).transpose *ᵥ u) q -
      ((actualJacobian139 x y 0).transpose *ᵥ u) q = _
  rw [actualJacobianOut139, actualJacobianOut139]
  simp only [Pi.zero_apply, mul_zero, zero_add, ← Finset.sum_sub_distrib,
    add_sub_cancel_right, pairTangent139]
  rw [Finset.sum_eq_single i]
  · simp [spike139]
  · intro j _ hj; simp [spike139,hj]
  · simp

omit [Infinite K] in
private theorem deltaXOut139
    (y : I → B → K) (z : I → C → K) (i : I) (e : A → K)
    (u : I × Arms139 A B C → K) :
    (actualJacobian139 (spike139 i e) y z - actualJacobian139 0 y z).transpose *ᵥ u =
       (fun q => e q.1.1 * u (i,.inr (.inl q.1.2)) * z i q.2) +
       (fun q => e q.1.1 * y i q.1.2 * u (i,.inr (.inr q.2))) := by
  funext q
  rw [Matrix.transpose_sub,Matrix.sub_mulVec]
  change ((actualJacobian139 (spike139 i e) y z).transpose *ᵥ u) q -
      ((actualJacobian139 0 y z).transpose *ᵥ u) q = _
  rw [actualJacobianOut139,actualJacobianOut139]
  simp only [Pi.zero_apply, zero_mul, add_zero, ← Finset.sum_sub_distrib]
  rw [show (∑ j, ((u (j,Sum.inl q.1.1) * y j q.1.2 +
      spike139 i e j q.1.1 * u (j,Sum.inr (Sum.inl q.1.2))) * z j q.2 +
      spike139 i e j q.1.1 * y j q.1.2 * u (j,Sum.inr (Sum.inr q.2)) -
      u (j,Sum.inl q.1.1) * y j q.1.2 * z j q.2)) =
      ∑ j, (spike139 i e j q.1.1 * u (j,Sum.inr (Sum.inl q.1.2)) * z j q.2 +
      spike139 i e j q.1.1 * y j q.1.2 * u (j,Sum.inr (Sum.inr q.2))) by
      apply Finset.sum_congr rfl; intro j _; ring]
  rw [Finset.sum_eq_single i]
  · simp [spike139]
  · intro j _ hj; simp [spike139,hj]
  · simp

omit [Infinite K] in
private theorem deltaYOut139
    (x : I → A → K) (z : I → C → K) (i : I) (e : B → K)
    (u : I × Arms139 A B C → K) :
    (actualJacobian139 x (spike139 i e) z - actualJacobian139 x 0 z).transpose *ᵥ u =
       (fun q => u (i,.inl q.1.1) * e q.1.2 * z i q.2) +
       (fun q => x i q.1.1 * e q.1.2 * u (i,.inr (.inr q.2))) := by
  funext q
  rw [Matrix.transpose_sub,Matrix.sub_mulVec]
  change ((actualJacobian139 x (spike139 i e) z).transpose *ᵥ u) q -
      ((actualJacobian139 x 0 z).transpose *ᵥ u) q = _
  rw [actualJacobianOut139,actualJacobianOut139]
  simp only [Pi.zero_apply, mul_zero, zero_mul, zero_add, add_zero, ← Finset.sum_sub_distrib]
  rw [show (∑ j, ((u (j,Sum.inl q.1.1) * spike139 i e j q.1.2 +
      x j q.1.1 * u (j,Sum.inr (Sum.inl q.1.2))) * z j q.2 +
      x j q.1.1 * spike139 i e j q.1.2 * u (j,Sum.inr (Sum.inr q.2)) -
      x j q.1.1 * u (j,Sum.inr (Sum.inl q.1.2)) * z j q.2)) =
      ∑ j, (u (j,Sum.inl q.1.1) * spike139 i e j q.1.2 * z j q.2 +
      x j q.1.1 * spike139 i e j q.1.2 * u (j,Sum.inr (Sum.inr q.2))) by
      apply Finset.sum_congr rfl; intro j _; ring]
  rw [Finset.sum_eq_single i]
  · simp [spike139]
  · intro j _ hj; simp [spike139,hj]
  · simp

omit [Infinite K] in
private theorem add_cancel_pair139 (a b c d : K) (h₁ : a+b=0) (h₂ : c+d=0)
    (h₃ : b+d=0) : a+c=0 := by
  calc
    a+c = (a+b)+(c+d)-(b+d) := by ring
    _ = 0 := by simp [h₁,h₂,h₃]

/-- The entire moving-pair contact test. The base rank and conormal-support
maximality are those of the actual unprojected three-arm Jacobian. -/
theorem actual_moving_pair_contact139
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K) (hf : actualJacobian139 x y z * f=0)
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K), (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hSupport : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K) (g : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z' * g = 0 →
      (conormalMatrix139 g).rank ≤ (conormalMatrix139 f).rank)
    (w : A × B → K) (e : C → K) (u : I × Arms139 A B C → K)
    (he : (conormalMatrix139 f) *ᵥ e = 0)
    (hw : ∀ v : C → K, w ⬝ᵥ ((conormalMatrix139 f) *ᵥ v) = 0)
    (hu : (actualJacobian139 x y z).transpose *ᵥ u =
      fun q : (A × B) × C => w q.1 * e q.2) :
    (∀ i (e' : C → K), tensorEval139 f
      (pairTangent139 (x i) (y i) (fun j => u (i,.inl j))
                               (fun j => u (i,.inr (.inl j)))) e' = 0) ∧
    ∀ i (ηa : A → K) (ηb : B → K),
      (∀ e', tensorEval139 f (pairTangent139 (x i) (y i) ηa ηb) e' = 0) →
      tensorEval139 f (fun p =>
        ηa p.1 * u (i,.inr (.inl p.2)) + u (i,.inl p.1) * ηb p.2) (z i) = 0 := by
  constructor
  · intro i e'
    have hz := moving_pair_conormal_derivative139 (actualJacobian139 x y z)
      (actualJacobian139 x y (spike139 i e') - actualJacobian139 x y 0) f
      (fun t => by rw [← actualJacobianLineZ139]; exact hRank _ _ _) hf
      (fun t g hr hg => by
        rw [← actualJacobianLineZ139] at hr hg
        exact hSupport _ _ _ g hr hg) w e u he hw hu
    rw [deltaZOut139] at hz
    exact hz
  · intro i ηa ηb hη
    have hxD := moving_pair_conormal_derivative139 (actualJacobian139 x y z)
      (actualJacobian139 (spike139 i ηa) y z - actualJacobian139 0 y z) f
      (fun t => by rw [← actualJacobianLineX139]; exact hRank _ _ _) hf
      (fun t g hr hg => by
        rw [← actualJacobianLineX139] at hr hg
        exact hSupport _ _ _ g hr hg) w e u he hw hu
    have hyD := moving_pair_conormal_derivative139 (actualJacobian139 x y z)
      (actualJacobian139 x (spike139 i ηb) z - actualJacobian139 x 0 z) f
      (fun t => by rw [← actualJacobianLineY139]; exact hRank _ _ _) hf
      (fun t g hr hg => by
        rw [← actualJacobianLineY139] at hr hg
        exact hSupport _ _ _ g hr hg) w e u he hw hu
    rw [deltaXOut139, add_dotProduct] at hxD
    rw [deltaYOut139, add_dotProduct] at hyD
    have hHess := tensorEval_left_add139 f
      (fun p => ηa p.1*u (i,.inr (.inl p.2))) (fun p => u (i,.inl p.1)*ηb p.2) (z i)
    have hB := tensorEval_left_add139 f
      (fun p => ηa p.1*y i p.2) (fun p => x i p.1*ηb p.2) (fun j => u (i,.inr (.inr j)))
    have hη' := hη (fun j => u (i,.inr (.inr j)))
    change tensorEval139 f ((fun p => ηa p.1*y i p.2) + (fun p => x i p.1*ηb p.2))
        (fun j => u (i,.inr (.inr j))) = 0 at hη'
    rw [hB] at hη'
    change tensorEval139 f (fun p => ηa p.1*u (i,.inr (.inl p.2))) (z i) +
      tensorEval139 f (fun p => ηa p.1*y i p.2) (fun j => u (i,.inr (.inr j))) = 0 at hxD
    change tensorEval139 f (fun p => u (i,.inl p.1)*ηb p.2) (z i) +
      tensorEval139 f (fun p => x i p.1*ηb p.2) (fun j => u (i,.inr (.inr j))) = 0 at hyD
    rw [show (fun p : A × B =>
      ηa p.1 * u (i,.inr (.inl p.2)) + u (i,.inl p.1) * ηb p.2) =
      (fun p => ηa p.1*u (i,.inr (.inl p.2))) + (fun p => u (i,.inl p.1)*ηb p.2) from rfl,
      hHess]
    exact add_cancel_pair139 _ _ _ _ hxD hyD hη'

#print axioms actual_moving_pair_contact139
end
end RectangularH3.Projective
