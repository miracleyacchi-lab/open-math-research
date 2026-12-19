import CoreFanContactMotion340

namespace RectangularH3.FortyEight.SmallWide.ContactMotion340
open RectangularH3.Projective.MotionLift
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

end
end RectangularH3.FortyEight.SmallWide.ContactMotion340

namespace RectangularH3.FortyEight.SmallWide.ContactMotion340
open RectangularH3.Projective.MotionLift
open Matrix LinearMap Module
noncomputable section
variable {K I V C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype V] [Fintype C]

def dotDual139 {J : Type*} [Fintype J] (v : J → K) : Module.Dual K (J → K) where
  toFun w := v ⬝ᵥ w
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' c w := by
    exact dotProduct_smul _ _ _

omit [Infinite K] in
private theorem dotDual_injective139 {J : Type*} [Fintype J] :
    Function.Injective (dotDual139 (K:=K) (J:=J)) := by
  classical
  intro x y h
  funext i
  have H := DFunLike.congr_fun h (Pi.single i (1:K))
  change x ⬝ᵥ Pi.single i 1 = y ⬝ᵥ Pi.single i 1 at H
  simpa [dotProduct,Pi.single_apply, mul_ite] using H

omit [Infinite K] in
private theorem dotDual_surjective139 {J : Type*} [Fintype J] :
    Function.Surjective (dotDual139 (K:=K) (J:=J)) := by
  classical
  intro g
  refine ⟨fun j => g (Pi.single j (1:K)), ?_⟩
  apply LinearMap.ext
  intro v
  change (fun j => g (Pi.single j (1:K))) ⬝ᵥ v = g v
  have hv : ∑ i, v i • Pi.single i (1:K) = v := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply, mul_ite]
  conv_rhs => rw [← hv, map_sum]
  simp only [map_smul,dotProduct,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Infinite K] in
private theorem raw_range_of_orthogonal139 {J : Type*} [Fintype J]
    (A : Matrix I J K) (v : J → K)
    (hv : ∀ g, A *ᵥ g = 0 → v ⬝ᵥ g = 0) :
    ∃ u : I → K, A.transpose *ᵥ u = v := by
  classical
  have hd : dotDual139 v ∈ (LinearMap.ker A.mulVecLin).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    exact hv x (LinearMap.mem_ker.mp hx)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hd
  obtain ⟨φ,hφ⟩ := hd
  obtain ⟨u,hu⟩ := dotDual_surjective139 φ
  refine ⟨u,dotDual_injective139 ?_⟩
  rw [← hφ, ← hu]
  apply LinearMap.ext
  intro g
  change (A.transpose *ᵥ u) ⬝ᵥ g = u ⬝ᵥ (A *ᵥ g)
  rw [dotProduct_mulVec]
  congr 1
  funext j
  change (∑ i, A i j*u i)=(∑i, u i*A i j)
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem coordinate_nonfull_lift139
    (A : Matrix I (V × C) K) (f : Matrix (V × C) Unit K)
    (hf : A*f=0)
    (hMax : ∀ g : Matrix (V × C) Unit K, A*g=0 →
            (conormalMatrix139 g).rank ≤ (conormalMatrix139 f).rank)
    (w : V → K) (e : C → K)
    (he : (conormalMatrix139 f) *ᵥ e = 0)
    (hw : ∀ v : C → K, w ⬝ᵥ ((conormalMatrix139 f) *ᵥ v) = 0) :
    ∃ u : I → K, A.transpose *ᵥ u = fun j : V × C => w j.1*e j.2 := by
  classical
  apply raw_range_of_orthogonal139
  intro g hg
  let G : Matrix (V × C) Unit K := Matrix.of fun j _ => g j
  have hG : A*G=0 := by
    ext i j
    cases j
    exact congrFun hg i
  let T := conormalMatrix139 f
  let S := conormalMatrix139 G
  have hLine (t : K) : (T+t • S).mulVecLin = T.mulVecLin+t • S.mulVecLin := by
    apply LinearMap.ext
    intro v
    simp
  have hR (t : K) : finrank K (range (T.mulVecLin+t • S.mulVecLin)) ≤
      finrank K (range T.mulVecLin) := by
    rw [← hLine, ← Matrix.rank, ← Matrix.rank]
    change (conormalMatrix139 (f+t • G)).rank ≤ T.rank
    apply hMax
    simp [Matrix.mul_add, Matrix.mul_smul,hf,hG]
  obtain ⟨v,hv⟩ := maximal_line_kernel_into_support133 T.mulVecLin S.mulVecLin hR
      (LinearMap.mem_ker.mpr he)
  have hv' : T *ᵥ v=S *ᵥ e := hv
  have hh : w ⬝ᵥ (S *ᵥ e)=0 := by rw [← hv']; exact hw v
  convert hh using 1
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.mul_sum,
    S, conormalMatrix139,Matrix.of_apply,G]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end RectangularH3.FortyEight.SmallWide.ContactMotion340

namespace RectangularH3.FortyEight.SmallWide.ContactMotion340
open RectangularH3.Projective.MotionLift
open Matrix LinearMap Module
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
private theorem eval_support_product139
    (f : Matrix ((A × B) × C) Unit K) (w : A × B → K) (e : C → K) :
    tensorEval139 f w e = w ⬝ᵥ ((conormalMatrix139 f) *ᵥ e) := by
  classical
  simp only [tensorEval139,dotProduct,Fintype.sum_prod_type,Matrix.col,Matrix.transpose_apply,
    conormalMatrix139,Matrix.of_apply,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

def pairSupportPerp139 (f : Matrix ((A × B) × C) Unit K) :
    Submodule K (A × B → K) where
  carrier := {w | ∀ e : C → K, w ⬝ᵥ ((conormalMatrix139 f) *ᵥ e) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy e
    rw [add_dotProduct,hx e,hy e,add_zero]
  smul_mem' := by
    intro a x hx e
    rw [smul_dotProduct, hx e,smul_zero]

def actualPairContact139 (x : A → K) (y : B → K) (z : C → K)
    (f : Matrix ((A × B) × C) Unit K) : Set (A × B → K) :=
  {w | ∃ ua : A → K, ∃ ub : B → K,
      w = pairTangent139 x y ua ub ∧ (∀ e, tensorEval139 f w e = 0) ∧
      ∀ ηa : A → K, ∀ ηb : B → K,
        (∀ e, tensorEval139 f (pairTangent139 x y ηa ηb) e = 0) →
        tensorEval139 f (fun p => ηa p.1 * ub p.2 + ua p.1 * ηb p.2) z = 0}

def actualPairContactSum139 (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K) : Submodule K (A × B → K) :=
  Submodule.span K (⋃ i, actualPairContact139 (x i) (y i) (z i) f)

def actualRadialSpan139 (x : I → A → K) (y : I → B → K) : Submodule K (A × B → K) :=
  Submodule.span K (Set.range fun i => fun p : A × B => x i p.1*y i p.2)

omit [Infinite K] [Fintype I] [DecidableEq I] in
private theorem literal_radial_annihilates139 (x : I → A → K) (y : I → B → K)
    (z : I → C → K) (f : Matrix ((A × B) × C) Unit K)
    (hf : actualJacobian139 x y z * f = 0) (i : I) :
    (fun p : A × B => x i p.1*y i p.2) ∈ pairSupportPerp139 f := by
  classical
  intro e
  have hEntry (c : C) : ∑ p : A × B, (x i p.1*y i p.2)*f (p,c) () = 0 := by
    have hz := congrFun (congrFun hf (i, Sum.inr (Sum.inr c))) ()
    simp only [Matrix.mul_apply, actualJacobian139, Matrix.of_apply,
      Matrix.zero_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hz ⊢
    exact hz
  change (fun p : A × B => x i p.1*y i p.2) ⬝ᵥ
      ((conormalMatrix139 f) *ᵥ e) = 0
  simp only [dotProduct, Matrix.mulVec, conormalMatrix139, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hh : (∑ p : A × B, x i p.1*y i p.2*(f (p,j) ()*e j)) =
      (∑ p : A × B, x i p.1*y i p.2*f (p,j) ())*e j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hh,hEntry,zero_mul]

theorem actual_nonfull_contact_span139
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K)
    (hf : actualJacobian139 x y z * f = 0)
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K), (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hSupp : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K) (g : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z' * g = 0 →
      (conormalMatrix139 g).rank ≤ (conormalMatrix139 f).rank)
    (hp : (conormalMatrix139 f).rank < Fintype.card C) :
    actualPairContactSum139 x y z f ⊔ actualRadialSpan139 x y = pairSupportPerp139 f := by
  classical
  apply le_antisymm
  · apply sup_le
    · apply Submodule.span_le.mpr
      intro p hp'
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp'
      obtain ⟨ua,ub,_,hB,_⟩ := hi
      intro e
      rw [← eval_support_product139]
      exact hB e
    · apply Submodule.span_le.mpr
      rintro p ⟨i,rfl⟩
      exact literal_radial_annihilates139 x y z f hf i
  · intro w hw
    let T := (conormalMatrix139 f).mulVecLin
    have hneq : LinearMap.ker T ≠ ⊥ := by
      intro hbot
      have hn := T.finrank_range_add_finrank_ker
      change (conormalMatrix139 f).rank + finrank K (LinearMap.ker T) =
        finrank K (C → K) at hn
      rw [hbot,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card] at hn
      exact (Nat.ne_of_lt hp) hn
    obtain ⟨e,he,he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneq
    have he' : conormalMatrix139 f *ᵥ e = 0 := LinearMap.mem_ker.mp he
    have hec : ∃ c, e c ≠ 0 := by
      by_contra! hc
      exact he0 (funext hc)
    obtain ⟨c,hc⟩ := hec
    obtain ⟨u,hu⟩ := coordinate_nonfull_lift139 (actualJacobian139 x y z) f hf
      (fun g hg => hSupp x y z g rfl hg) w e he' hw
    let t : I → A × B → K := fun i =>
      pairTangent139 (x i) (y i) (fun j => u (i,.inl j)) (fun j => u (i,.inr (.inl j)))
    have hContact := actual_moving_pair_contact139 x y z f hf hRank hSupp w e u he' hw hu
    have hT (i : I) : t i ∈ actualPairContactSum139 x y z f := by
      apply Submodule.subset_span
      apply Set.mem_iUnion.mpr
      exact ⟨i, (fun j => u (i,.inl j)), (fun j => u (i,.inr (.inl j))), rfl,
        hContact.1 i, hContact.2 i⟩
    let R : I → A × B → K := fun i p => x i p.1*y i p.2
    have hR (i : I) : R i ∈ actualRadialSpan139 x y := Submodule.subset_span ⟨i,rfl⟩
    have hEq : e c • w = (∑ i, z i c • t i) + ∑ i, u (i,.inr (.inr c)) • R i := by
      funext p
      have h := congrFun hu (p,c)
      rw [actualJacobianOut139] at h
      simp only [t, R, pairTangent139, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      calc
        e c * w p = w p * e c := mul_comm _ _
        _ = _ := by
          rw [← h]
          apply Finset.sum_congr rfl
          intro i _
          ring
    have hsum₁ : (∑ i, z i c • t i) ∈ actualPairContactSum139 x y z f :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hT i))
    have hsum₂ : (∑ i, u (i,.inr (.inr c)) • R i) ∈ actualRadialSpan139 x y :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hR i))
    have hew : e c • w ∈ actualPairContactSum139 x y z f ⊔ actualRadialSpan139 x y := by
      rw [hEq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hsum₁) (Submodule.mem_sup_right hsum₂)
    have hmul := Submodule.smul_mem (actualPairContactSum139 x y z f ⊔ actualRadialSpan139 x y) (e c)⁻¹ hew
    rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at hmul

omit [Infinite K] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem projectivize_contact_span139 (S P R : Submodule K (A × B → K))
    (h : S ⊔ R = P) : S.map R.mkQ = P.map R.mkQ := by
  have hbot : R.map R.mkQ = ⊥ := by
    apply bot_unique
    rintro y ⟨v,hv,rfl⟩
    rw [Submodule.mem_bot, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hv
  rw [← h, Submodule.map_sup, hbot, sup_bot_eq]

end
end RectangularH3.FortyEight.SmallWide.ContactMotion340

namespace RectangularH3.FortyEight.SmallWide.ContactMotion340
#print axioms actual_nonfull_contact_span139
end RectangularH3.FortyEight.SmallWide.ContactMotion340
