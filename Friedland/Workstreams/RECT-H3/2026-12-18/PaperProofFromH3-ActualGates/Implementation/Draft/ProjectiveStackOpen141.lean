import ProjectiveRankOpenTests141

/-! Actual common marked open tests for the true dependency stack.
All blocks are literal polynomial readouts from the same marks; the
stack is not sampled as an arbitrary linear map. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

def jacPolynomialState141 (s : MarkedState141 K[X] I A B C) :
    Matrix (I × Arms139 A B C) ((A × B) × C) K[X] :=
  Matrix.of fun p q =>
    match p.2 with
    | .inl i => if i=q.1.1 then s.y p.1 q.1.2 * s.z p.1 q.2 else 0
    | .inr (.inl j) => if j=q.1.2 then s.x p.1 q.1.1 * s.z p.1 q.2 else 0
    | .inr (.inr k) => if k=q.2 then s.x p.1 q.1.1 * s.y p.1 q.1.2 else 0

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] [DecidableEq I] in
theorem jacPolynomialState_at141 (s : MarkedState141 K[X] I A B C) (t : K) :
    atParam (jacPolynomialState141 s) t = (s.at t).jac := by
  ext ⟨i,p⟩ q
  rcases p with a | (b|c) <;> simp only [jacPolynomialState141,atParam,Matrix.map_apply,
    MarkedState141.jac,MarkedState141.at,actualJacobian139,Matrix.of_apply] <;>
    split_ifs <;> simp

def pairReadout141 {S : Type*} [Zero S] (s : MarkedState141 S I A B C) (i : I) :
    Matrix (A × B) (I × Arms139 A B C) S :=
  Matrix.of fun p q =>
    if q.1=i then
      match q.2 with
      | .inl a => if a=p.1 then s.y i p.2 else 0
      | .inr (.inl b) => if b=p.2 then s.x i p.1 else 0
      | .inr (.inr _) => 0
    else 0

def radialReadout141 {S : Type*} [Mul S] (s : MarkedState141 S I A B C) :
    Matrix (A × B) I S := Matrix.of fun p j => s.x j p.1*s.y j p.2

omit [Infinite K] [DecidableEq C] in
theorem pairReadout_mulVec141 (s : MarkedState141 K I A B C) (i : I)
    (u : I × Arms139 A B C → K) :
    (pairReadout141 s i) *ᵥ u = relationPair140 s.x s.y u i := by
  classical
  funext p
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,pairReadout141,Matrix.of_apply,
    ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    relationPair140,pairTangent139,Fintype.sum_sum_type,Finset.sum_const_zero,add_zero]
  ring

omit [Infinite K] [Fintype A] [Fintype B] in
theorem radialReadout_mulVec141 (s : MarkedState141 K I A B C) (u : I → K) :
    (radialReadout141 s) *ᵥ u = radialLinear140 s.x s.y u := rfl

def actualStackMatrix141 (s : MarkedState141 K I A B C) (i : I) :
    Matrix (((A × B) × C) ⊕ (A × B)) ((I × Arms139 A B C) ⊕ I) K :=
  Matrix.fromBlocks s.jac.transpose 0 (pairReadout141 s i) (radialReadout141 s)

def polynomialStackMatrix141 (s : MarkedState141 K[X] I A B C) (i : I) :
    Matrix (((A × B) × C) ⊕ (A × B)) ((I × Arms139 A B C) ⊕ I) K[X] :=
  Matrix.fromBlocks (jacPolynomialState141 s).transpose 0 (pairReadout141 s i) (radialReadout141 s)

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] in
theorem polynomialStack_at141 (s : MarkedState141 K[X] I A B C) (i : I) (t : K) :
    atParam (polynomialStackMatrix141 s i) t = actualStackMatrix141 (s.at t) i := by
  have hPair : atParam (pairReadout141 s i) t = pairReadout141 (s.at t) i := by
    ext p ⟨j,q⟩
    rcases q with q | (q|q) <;>
      simp only [pairReadout141,atParam,Matrix.map_apply,Matrix.of_apply,MarkedState141.at] <;>
      split_ifs <;> simp
  have hRad : atParam (radialReadout141 s) t = radialReadout141 (s.at t) := by
    ext p j
    simp [radialReadout141,atParam,MarkedState141.at]
  unfold polynomialStackMatrix141 actualStackMatrix141
  rw [show atParam (Matrix.fromBlocks (jacPolynomialState141 s).transpose 0
      (pairReadout141 s i) (radialReadout141 s)) t =
      Matrix.fromBlocks (atParam (jacPolynomialState141 s) t).transpose 0
        (atParam (pairReadout141 s i) t) (atParam (radialReadout141 s) t) from by
      ext (p|p) (q|q) <;> simp [atParam]]
  rw [jacPolynomialState_at141,hPair,hRad]

omit [Infinite K] in
theorem actualStack_matrix_rank141 (s : MarkedState141 K I A B C) (i : I) :
    let F := s.jac.transpose.mulVecLin
    let X := relationPairLinear140 (C:=C) s.x s.y i
    let G := radialLinear140 s.x s.y
    (actualStackMatrix141 s i).rank =
      finrank K (LinearMap.range ((F.comp (LinearMap.fst K _ _)).prod (X.coprod G))) := by
  classical
  let e₀ := LinearEquiv.sumArrowLequivProdArrow (I × Arms139 A B C) I K K
  let e₁ := LinearEquiv.sumArrowLequivProdArrow ((A × B) × C) (A × B) K K
  let M := actualStackMatrix141 s i
  let F := s.jac.transpose.mulVecLin
  let X := relationPairLinear140 (C:=C) s.x s.y i
  let G := radialLinear140 s.x s.y
  let W := ((F.comp (LinearMap.fst K _ _)).prod (X.coprod G))
  have hM : e₁.toLinearMap.comp M.mulVecLin = W.comp e₀.toLinearMap := by
    apply LinearMap.ext
    intro u
    change e₁ (M *ᵥ u) = W (e₀ u)
    rw [show M*ᵥ u = Sum.elim (s.jac.transpose *ᵥ (u∘Sum.inl))
        (relationPair140 s.x s.y (u∘Sum.inl) i + G (u∘Sum.inr)) from by
      unfold M actualStackMatrix141
      rw [Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,add_zero,pairReadout_mulVec141,
        radialReadout_mulVec141]]
    rfl
  have hr := congrArg LinearMap.range hM
  simp only [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top] at hr
  change finrank K (LinearMap.range M.mulVecLin)=finrank K (LinearMap.range W)
  rw [← hr,LinearEquiv.finrank_map_eq]

omit [Infinite K] in
theorem actual_stack_rank_open141 (i : I) (k : ℕ) :
    PolyOpenTest141 (fun s : MarkedState141 K I A B C => k ≤ (actualStackMatrix141 s i).rank) :=
  polynomial_matrix_rank_predicate141 (fun s => actualStackMatrix141 s i)
    (fun s => polynomialStackMatrix141 s i) (fun s t => polynomialStack_at141 s i t) k

#print axioms actualStack_matrix_rank141
#print axioms actual_stack_rank_open141
end
end RectangularH3.Projective
