import PacketTransfer
import Target

/-! From a genuine packet test to the exact H3 complex and bounded-grid interfaces. -/
namespace RectangularH3.Packet

noncomputable section

variable {a b c r : ℕ} {J : Type*} [Fintype J]
variable (x : ListOf r a) (y : ListOf r b) (z : ListOf r c) (f : ListOf r a)
    (s : Fin r → ℂ) (V : ListOf r a) (p : Plan J x f s)

theorem complex_of_top (h : tangentRows x y z = ⊤) : ComplexSpan a b c r := by
  refine ⟨x,y,z,?_⟩
  intro T
  have hh : (fun ijk => T ijk.1 ijk.2.1 ijk.2.2) ∈ tangentRows x y z := by
    rw [h]
    exact Submodule.mem_top
  obtain ⟨u,v,w,he⟩ := hh
  exact ⟨u,v,w,fun i j k => congrFun he (i,j,k)⟩

theorem complex_of_filled (h : filled x y z f s V p = ⊤) :
    ComplexSpan a b c r := by
  obtain ⟨θ,δ,_,_,ht⟩ := lift_filled x y z f s V p h
  exact complex_of_top _ y z ht

theorem grid_of_filled (h : filled x y z f s V p = ⊤) :
    GridSpan a b c r :=
  grid_of_complex (complex_of_filled x y z f s V p h)

/-- A projected test is sufficient when the actual front covers the
projection kernel, and all residual classes can be hit jointly by allowed
ordinary-dependency charges. No direct ambient determinant is evaluated. -/
theorem filled_of_residual {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (π : Ambient a b c →ₗ[ℂ] Q)
    (hfront : LinearMap.ker π ≤ front x y z f s p)
    (hres : ∀ q : Q, ∃ u ∈ charges x y z f s p, π (driftMap x y z f s V p u) = q) :
    filled x y z f s V p = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨u,hu,he⟩ := hres (π t)
  have hk : t - driftMap x y z f s V p u ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker,map_sub,he,sub_self]
  have hv : driftMap x y z f s V p u ∈
      (charges x y z f s p).map (driftMap x y z f s V p) :=
    Submodule.mem_map.mpr ⟨u,hu,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,hfront hk,_,hv, sub_add_cancel _ _⟩

theorem grid_of_residual {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (π : Ambient a b c →ₗ[ℂ] Q)
    (hfront : LinearMap.ker π ≤ front x y z f s p)
    (hres : ∀ q : Q, ∃ u ∈ charges x y z f s p, π (driftMap x y z f s V p u) = q) :
    GridSpan a b c r :=
  grid_of_filled x y z f s V p (filled_of_residual x y z f s V p π hfront hres)

end

#print axioms complex_of_filled
#print axioms grid_of_filled
#print axioms grid_of_residual

end RectangularH3.Packet
