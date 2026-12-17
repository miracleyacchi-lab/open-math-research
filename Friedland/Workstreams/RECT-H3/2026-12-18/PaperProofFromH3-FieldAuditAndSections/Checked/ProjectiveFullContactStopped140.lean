import ProjectiveActualStoppedMarker140

/-! The full-support stopped-marker conclusion from the genuine marked
motions. This last bridge is purely exact duality on the literal pair
and two-arm coordinates. -/
namespace RectangularH3.Projective
open Matrix LinearMap Polynomial
noncomputable section

variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

omit [Infinite K] in
private theorem marker_dot140 {J U : Type*} [Fintype J] [Fintype U]
    (L : Matrix U J K) (u : U → K) (v : J → K) :
    (L.transpose *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (L *ᵥ v) := by
  classical
  rw [dotProduct_mulVec]
  congr 1
  funext j
  change (∑ i, L i j*u i) = ∑ i, u i*L i j
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- If every form in the joint contact annihilator is realized as
the moved chosen form at a genuinely stopped label, the horizontal
tangent embedded at that label annihilates the same entire space.
The realization premise specifies actual configuration velocities and
the literal first coefficient, not a presumed contact equation. -/
theorem full_contact_stopped_from_realization140
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f : Matrix ((A × B) × C) Unit K)
    (i : I) (Z : Submodule K (A × B → K))
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K),
      (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hf : actualJacobian139 x y z*f=0)
    (hMark : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K)
      (s : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z'*s=0 →
      (markerTest140 (x' i) (y' i)*conormalMatrix139 s).rank ≤
      (markerTest140 (x i) (y i)*conormalMatrix139 f).rank)
    (e : C → K) (he : (markerTest140 (x i) (y i)*conormalMatrix139 f) *ᵥ e=0)
    (real : ∀ G ∈ Z, ∃ (dx : I → A → K) (dy : I → B → K) (dz : I → C → K)
      (g : Matrix ((A × B) × C) Unit K),
      dx i=0 ∧ dy i=0 ∧ (conormalMatrix139 g) *ᵥ e=G ∧
      pCoeff 1 (actualPolynomialJacobian140 x dx y dy z dz)*f+
        actualJacobian139 x y z*g=0)
    (u : (A ⊕ B) → K)
    (hu : ∀ v : C → K,
      ((markerTest140 (x i) (y i)).transpose *ᵥ u) ⬝ᵥ
        ((conormalMatrix139 f) *ᵥ v)=0) :
    ∀ G ∈ Z, ((markerTest140 (x i) (y i)).transpose *ᵥ u) ⬝ᵥ G=0 := by
  classical
  intro G hG
  obtain ⟨dx,dy,dz,g,hx,hy,hmove,hg⟩ := real G hG
  obtain ⟨v,hv⟩ := actual_stopped_marker_derivative140
    x dx y dy z dz f g i hx hy hRank hf hg hMark e he
  have hv' : markerTest140 (x i) (y i) *ᵥ ((conormalMatrix139 f) *ᵥ v) =
      markerTest140 (x i) (y i) *ᵥ G := by
    change (markerTest140 (x i) (y i)*conormalMatrix139 f) *ᵥ v =
      (markerTest140 (x i) (y i)*conormalMatrix139 g) *ᵥ e at hv
    rw [Matrix.mulVec_mulVec,hv,← Matrix.mulVec_mulVec,hmove]
  rw [marker_dot140,← hv',← marker_dot140,hu]

#print axioms full_contact_stopped_from_realization140
end
end RectangularH3.Projective
