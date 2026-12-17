import ProjectiveStackOpen141
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! A marked projective tangent of expected dimension is witnessed by
ordinary rank of the raw radial+two-arm column matrix. Exact subspace
readout and polynomial availability are proved on the literal marks. -/
namespace RectangularH3.Projective
open Matrix LinearMap Module Polynomial
noncomputable section
variable {K I A B C : Type*} [Field K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B]

def augmentedPairMatrix141 (s : MarkedState141 K I A B C) (i : I) :
    Matrix (A × B) ((A ⊕ B) ⊕ I) K :=
  Matrix.fromCols (markerTest140 (s.x i) (s.y i)).transpose (radialReadout141 s)

def augmentedPairPolynomial141 (s : MarkedState141 K[X] I A B C) (i : I) :
    Matrix (A × B) ((A ⊕ B) ⊕ I) K[X] :=
  Matrix.fromCols (markerPolynomial141 (s.x i) (s.y i)).transpose (radialReadout141 s)

omit [Fintype I] [Fintype A] [Fintype B] [Fintype C] in
theorem augmentedPairPolynomial_at141 (s : MarkedState141 K[X] I A B C) (i : I) (t : K) :
    atParam (augmentedPairPolynomial141 s i) t = augmentedPairMatrix141 (s.at t) i := by
  ext p (q|j)
  · have h := congrFun (congrFun (markerPolynomial_at141 s i t) q) p
    exact h
  · simp [augmentedPairPolynomial141,augmentedPairMatrix141,atParam,radialReadout141,MarkedState141.at]

omit [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] in
theorem radialReadout_rank141 (s : MarkedState141 K I A B C) :
    (radialReadout141 s).rank = finrank K (actualRadialSpan139 s.x s.y) := by
  have h : (radialReadout141 s).mulVecLin = radialLinear140 s.x s.y := by
    apply LinearMap.ext
    exact radialReadout_mulVec141 s
  rw [Matrix.rank,h,radial_linear_range140]

omit [Fintype C] in
theorem augmentedPair_raw_dim141 (s : MarkedState141 K I A B C) (i : I) :
    (augmentedPairMatrix141 s i).rank =
      finrank K (((LinearMap.range (markerTest140 (s.x i) (s.y i)).transpose.mulVecLin) ⊔
        actualRadialSpan139 s.x s.y):Submodule K (A × B → K)) := by
  classical
  let e := LinearEquiv.sumArrowLequivProdArrow (A⊕B) I K K
  let M := augmentedPairMatrix141 s i
  let T := (markerTest140 (s.x i) (s.y i)).transpose.mulVecLin
  let R := radialLinear140 s.x s.y
  have hM : M.mulVecLin = (T.coprod R).comp e.toLinearMap := by
    apply LinearMap.ext
    intro w
    change M*ᵥ w = T (e w).1+R (e w).2
    unfold M augmentedPairMatrix141
    rw [Matrix.fromCols_mulVec,radialReadout_mulVec141]
    rfl
  rw [Matrix.rank,show (augmentedPairMatrix141 s i).mulVecLin = _ from hM,
    LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,LinearMap.range_coprod,
    radial_linear_range140]

private theorem quotient_dim_sup_radial141 {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T R : Submodule K V) :
    finrank K (T.map R.mkQ) + finrank K R = finrank K ((T⊔R):Submodule K V) := by
  have h := (R.mkQ.domRestrict (T⊔R)).finrank_range_add_finrank_ker
  have hbot : R.map R.mkQ=⊥ := by
    apply bot_unique
    rintro _ ⟨v,hv,rfl⟩
    rw [Submodule.mem_bot,← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hv
  rw [LinearMap.range_domRestrict,Submodule.map_sup,hbot,sup_bot_eq,
    LinearMap.ker_domRestrict,Submodule.ker_mkQ] at h
  have hfin : finrank K (R.comap (T⊔R).subtype) = finrank K R :=
    (Submodule.comapSubtypeEquivOfLe (show R ≤ T⊔R from le_sup_right)).finrank_eq
  rwa [hfin] at h

omit [Fintype C] in
theorem augmentedPair_projective_dim141 (s : MarkedState141 K I A B C) (i : I) :
    let R := actualRadialSpan139 s.x s.y
    let T := (LinearMap.range (markerTest140 (s.x i) (s.y i)).transpose.mulVecLin).map R.mkQ
    finrank K T + (radialReadout141 s).rank = (augmentedPairMatrix141 s i).rank := by
  dsimp only
  rw [radialReadout_rank141,augmentedPair_raw_dim141]
  exact quotient_dim_sup_radial141 _ _

omit [Fintype C] [DecidableEq A] [DecidableEq B] in
theorem actual_radial_rank_open141 (k : ℕ) :
    PolyOpenTest141 (fun s : MarkedState141 K I A B C => k ≤ (radialReadout141 s).rank) := by
  apply polynomial_matrix_rank_predicate141 (fun s => radialReadout141 s)
    (fun s => radialReadout141 s) _ k
  intro s t
  ext p j
  simp [radialReadout141,atParam,MarkedState141.at]

omit [Fintype C] in
theorem actual_augmented_pair_rank_open141 (i : I) (k : ℕ) :
    PolyOpenTest141 (fun s : MarkedState141 K I A B C => k ≤ (augmentedPairMatrix141 s i).rank) :=
  polynomial_matrix_rank_predicate141 (fun s => augmentedPairMatrix141 s i)
    (fun s => augmentedPairPolynomial141 s i) (fun s t => augmentedPairPolynomial_at141 s i t) k

#print axioms augmentedPair_projective_dim141
#print axioms actual_augmented_pair_rank_open141
end
end RectangularH3.Projective
