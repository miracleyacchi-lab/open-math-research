import ProjectiveLiteralVelocity140

/-! Solving the actual first-order velocity equations and evaluating the
genuinely stopped two-arm marker on its conormal arc are compatible. -/
namespace RectangularH3.Projective
open Matrix LinearMap
noncomputable section

variable {K I A B C : Type*} [Field K] [Infinite K]
  [Fintype I] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem actual_solved_stopped_marker140
    (x : I → A → K) (y : I → B → K) (z : I → C → K)
    (f g : Matrix ((A × B) × C) Unit K) (i : I)
    (hRank : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K),
      (actualJacobian139 x' y' z').rank ≤ (actualJacobian139 x y z).rank)
    (hf : actualJacobian139 x y z*f=0)
    (hMark : ∀ (x' : I → A → K) (y' : I → B → K) (z' : I → C → K)
      (s : Matrix ((A × B) × C) Unit K),
      (actualJacobian139 x' y' z').rank = (actualJacobian139 x y z).rank →
      actualJacobian139 x' y' z'*s=0 →
      (markerTest140 (x' i) (y' i)*conormalMatrix139 s).rank ≤
      (markerTest140 (x i) (y i)*conormalMatrix139 f).rank)
    (hRadial : ∀ j c, (∑ a : A, ∑ b : B, x j a*y j b*g ((a,b),c) ()) = 0)
    (hContact : ∀ j, ∀ u ∈ LinearMap.ker
      (restrictedHessian140 (localD140 (x j) (y j) f) (localH140 f (z j))),
      localD140 (x j) (y j) g (z j) u = 0)
    (hStop : localD140 (x i) (y i) g (z i)=0)
    (e : C → K) (he : (markerTest140 (x i) (y i)*conormalMatrix139 f) *ᵥ e=0) :
    (markerTest140 (x i) (y i)*conormalMatrix139 g) *ᵥ e ∈
      LinearMap.range (markerTest140 (x i) (y i)*conormalMatrix139 f).mulVecLin := by
  obtain ⟨dx,dy,dz,hx,hy,eqs⟩ :=
    actual_solve_stopped_first_order140 x y z f g i hRadial hContact hStop
  exact actual_stopped_marker_derivative140 x dx y dy z dz f g i hx hy hRank hf
    (actual_first_order_equations_supplied140 x dx y dy z dz f g eqs) hMark e he

#print axioms actual_solved_stopped_marker140
end
end RectangularH3.Projective
