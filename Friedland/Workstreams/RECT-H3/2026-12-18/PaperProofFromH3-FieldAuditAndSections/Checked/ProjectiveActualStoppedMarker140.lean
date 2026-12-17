import ProjectiveStoppedMarker140

/-! The stopped-label test on the literal three-arm Jacobian. Both pair
factors at the label are constant on the polynomial line, while all
other pair factors and all third factors may vary simultaneously. -/
namespace RectangularH3.Projective
open Matrix LinearMap Polynomial
noncomputable section

variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def affineCoordinate140 {U : Type*} (x dx : I → U → K) (i : I) (u : U) : K[X] :=
  Polynomial.C (x i u) + Polynomial.X * Polynomial.C (dx i u)

def actualPolynomialJacobian140
    (x dx : I → A → K) (y dy : I → B → K) (z dz : I → C → K) :
    Matrix (I × Arms139 A B C) ((A × B) × C) K[X] :=
  Matrix.of fun p q =>
    match p.2 with
    | .inl i => if i=q.1.1 then
        affineCoordinate140 y dy p.1 q.1.2 * affineCoordinate140 z dz p.1 q.2 else 0
    | .inr (.inl j) => if j=q.1.2 then
        affineCoordinate140 x dx p.1 q.1.1 * affineCoordinate140 z dz p.1 q.2 else 0
    | .inr (.inr k) => if k=q.2 then
        affineCoordinate140 x dx p.1 q.1.1 * affineCoordinate140 y dy p.1 q.1.2 else 0

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] in
theorem actualPolynomialJacobian_at140
    (x dx : I → A → K) (y dy : I → B → K) (z dz : I → C → K) (t : K) :
    atParam (actualPolynomialJacobian140 x dx y dy z dz) t =
      actualJacobian139 (x+t • dx) (y+t • dy) (z+t • dz) := by
  ext ⟨i,g⟩ ⟨⟨j,k⟩,l⟩
  rcases g with g | (g|g) <;>
    simp only [atParam, Matrix.map_apply, actualPolynomialJacobian140,
      actualJacobian139, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] <;> split_ifs <;> simp [affineCoordinate140] <;> ring

omit [Infinite K] [Fintype I] [Fintype A] [Fintype B] [Fintype C] in
theorem actualPolynomialJacobian_at_zero140
    (x dx : I → A → K) (y dy : I → B → K) (z dz : I → C → K) :
    atParam (actualPolynomialJacobian140 x dx y dy z dz) 0 =
      actualJacobian139 x y z := by
  simp [actualPolynomialJacobian_at140]

def markerTest140 (x : A → K) (y : B → K) :
    Matrix (A ⊕ B) (A × B) K :=
  Matrix.of fun i p => match i with
  | .inl a => if a=p.1 then y p.2 else 0
  | .inr b => if b=p.2 then x p.1 else 0

/-- The base and maximality data use the literal raw marks. The assumed
first-order conormal solves the actual polynomial Jacobian's coefficient
equations. Given it, the theorem constructs its own genuine conormal arc. -/
theorem actual_stopped_marker_derivative140
    (x dx : I → A → K) (y dy : I → B → K) (z dz : I → C → K)
    (f g : Matrix ((A × B) × C) Unit K)
    (i : I) (hx : dx i=0) (hy : dy i=0)
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K),
      (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hf : actualJacobian139 x y z*f=0)
    (hg : pCoeff 1 (actualPolynomialJacobian140 x dx y dy z dz)*f+
        actualJacobian139 x y z*g=0)
    (hMark : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K)
      (s : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z'*s=0 →
      (markerTest140 (x' i) (y' i)*conormalMatrix139 s).rank ≤
      (markerTest140 (x i) (y i)*conormalMatrix139 f).rank)
    (e : C → K) (he : (markerTest140 (x i) (y i)*conormalMatrix139 f) *ᵥ e=0) :
    (markerTest140 (x i) (y i)*conormalMatrix139 g) *ᵥ e ∈
      LinearMap.range (markerTest140 (x i) (y i)*conormalMatrix139 f).mulVecLin := by
  let F := actualPolynomialJacobian140 x dx y dy z dz
  have hF0 : atParam F 0=actualJacobian139 x y z := actualPolynomialJacobian_at_zero140 ..
  apply stopped_marker_on_genuine_arc140 F (markerTest140 (x i) (y i)) f g
      _ (by rwa [hF0]) (by rwa [hF0]) _ e he
  · intro t
    rw [hF0,show atParam F t = actualJacobian139 (x+t • dx) (y+t • dy) (z+t • dz)
      from actualPolynomialJacobian_at140 ..]
    exact hRank _ _ _
  · intro t s hr hs
    have hFt : atParam F t = actualJacobian139 (x+t • dx) (y+t • dy) (z+t • dz) :=
      actualPolynomialJacobian_at140 ..
    rw [hFt, hF0] at hr
    rw [hFt] at hs
    have hh := hMark (x+t • dx) (y+t • dy) (z+t • dz) s hr hs
    simpa [Pi.add_apply,Pi.smul_apply,hx,hy] using hh

#print axioms actual_stopped_marker_derivative140
end
end RectangularH3.Projective
