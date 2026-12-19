import CoreFanMotionSeedOpen342

namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
noncomputable section

variable {P V D : Type*} [AddCommGroup P] [Module ℂ P]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]

/-- Algebraic interpolation for the full-support shadow argument. A marked
form is fixed but the independent form can be sent to any prescribed element
of the common annihilator. -/
theorem stationary_linear_interpolation355 (F G : P)
    (hG : G ∉ Submodule.span ℂ ({F} : Set P)) (u : D) :
    ∃ U : P →ₗ[ℂ] D, U F=0 ∧ U G=u := by
  let L := Submodule.span ℂ ({F} : Set P)
  have hG' : L.mkQ G ≠ 0 := by
    intro hh
    apply hG
    change G ∈ L
    rwa [← L.ker_mkQ,LinearMap.mem_ker]
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hG'
  let U := (LinearMap.toSpanSingleton ℂ D u).comp (φ.comp L.mkQ)
  have hF : L.mkQ F=0 := by
    rw [← LinearMap.mem_ker,L.ker_mkQ]
    exact Submodule.subset_span (Set.mem_singleton _)
  refine ⟨U,?_,?_⟩
  · simp [U,hF]
  · change LinearMap.toSpanSingleton ℂ D u (φ (L.mkQ G))=u
    rw [hφ,LinearMap.toSpanSingleton_apply_one]

def restrictedHessian355 (d : V →ₗ[ℂ] Module.Dual ℂ P)
    (h : V →ₗ[ℂ] Module.Dual ℂ V) :
    LinearMap.ker d →ₗ[ℂ] Module.Dual ℂ (LinearMap.ker d) :=
  (LinearMap.ker d).subtype.dualMap.comp (h.comp (LinearMap.ker d).subtype)

/-- Exact linearized contact equation at one pair. A covector killing the
restricted radical is cancelled by a pair velocity and a support velocity.
At a stationary prescribed label the solution is chosen to be zero. -/
theorem solve_contact_stationary355 [FiniteDimensional ℂ P]
    [FiniteDimensional ℂ V]
    (d : V →ₗ[ℂ] Module.Dual ℂ P) (h : V →ₗ[ℂ] Module.Dual ℂ V)
    (hSym : ∀ x y, h x y=h y x) (τ : Module.Dual ℂ V)
    (hRad : (LinearMap.ker d).subtype.dualMap τ ∈
      (LinearMap.ker (restrictedHessian355 d h)).dualAnnihilator) :
    ∃ (η : LinearMap.ker d) (v : P), h η.val+d.flip v+τ=0 ∧
      (τ=0 → η=0 ∧ v=0) := by
  classical
  by_cases hτ : τ=0
  · exact ⟨0,0,by simp [hτ],fun _ => ⟨rfl,rfl⟩⟩
  let B := LinearMap.ker d
  let H := restrictedHessian355 d h
  have hh : H.flip=H := by
    ext x y
    exact hSym y.val x.val
  have hRange : LinearMap.range H=(LinearMap.ker H).dualAnnihilator := by
    rw [LinearMap.dualAnnihilator_ker_eq_range_flip,hh]
  have hτ' : -(B.subtype.dualMap τ) ∈ LinearMap.range H := by
    rw [hRange]
    exact (LinearMap.ker H).dualAnnihilator.neg_mem hRad
  obtain ⟨η,hη⟩ := hτ'
  let r := -(h η.val+τ)
  have hr : r ∈ (LinearMap.ker d).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator r).mpr
    intro x hx
    have hη' := DFunLike.congr_fun hη (⟨x,hx⟩ : B)
    change h η.val x=-(τ x) at hη'
    simp [r,hη']
  rw [LinearMap.dualAnnihilator_ker_eq_range_flip] at hr
  obtain ⟨v,hv⟩ := hr
  refine ⟨η,v,?_,fun hz => (hτ hz).elim⟩
  rw [hv]
  dsimp only [r]
  abel

/-- The same prescribed support motion yields all pair contact equations
simultaneously and the chosen label i is stationary. -/
theorem stationary_contact_family355 {I : Type*} {L : I → Type*}
    [∀ j, AddCommGroup (L j)] [∀ j, Module ℂ (L j)]
    [∀ j, FiniteDimensional ℂ (L j)] [FiniteDimensional ℂ P]
    (F : I → P) (i : I) (G : P) (hG : G ∉ Submodule.span ℂ ({F i} : Set P))
    (u : D) (d : (j : I) → L j →ₗ[ℂ] Module.Dual ℂ P)
    (h : (j : I) → L j →ₗ[ℂ] Module.Dual ℂ (L j))
    (hSym : ∀ j x y, h j x y=h j y x)
    (E : (j : I) → D →ₗ[ℂ] Module.Dual ℂ (L j))
    (hD : ∀ j z, (LinearMap.ker (d j)).subtype.dualMap (E j z) ∈
      (LinearMap.ker (restrictedHessian355 (d j) (h j))).dualAnnihilator) :
    ∃ U : P →ₗ[ℂ] D, ∃ η : (j : I) → LinearMap.ker (d j), ∃ v : I → P,
      U (F i)=0 ∧ U G=u ∧ η i=0 ∧ v i=0 ∧
      ∀ j, h j (η j).val+(d j).flip (v j)+E j (U (F j))=0 := by
  classical
  obtain ⟨U,hU,hUG⟩ := stationary_linear_interpolation355 (F i) G hG u
  choose η v hv hz using fun j =>
    solve_contact_stationary355 (d j) (h j) (hSym j) (E j (U (F j))) (hD j _)
  have hi := hz i (by rw [hU,map_zero])
  exact ⟨U,η,v,hU,hUG,hi.1,hi.2,hv⟩

#print axioms stationary_linear_interpolation355
#print axioms solve_contact_stationary355
#print axioms stationary_contact_family355
end
end RectangularH3.FortyEight.SmallWide
