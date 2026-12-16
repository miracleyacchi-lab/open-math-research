import GPivot
import JointThreeMarks

namespace RectangularH3.OneSided
open scoped BigOperators
noncomputable section
variable {T P A C : Type*} [Fintype T] [Fintype P] [DecidableEq P]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]

def pAxis (p : P) : P → ℂ := fun q => if q=p then 1 else 0

theorem p_expand (w : P → ℂ) : w = ∑ p, w p • pAxis p := by
  funext q
  simp [pAxis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]

theorem p_axis_span : Submodule.span ℂ (Set.range (pAxis (P:=P))) = ⊤ := by
  apply top_unique
  intro w _
  rw [p_expand w]
  exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p,rfl⟩))

private theorem axis_dot (L : (P → ℂ) →ₗ[ℂ] ℂ) (w : P → ℂ) :
    L w = sharedDot w (fun p => L (pAxis p)) := by
  conv_lhs => rw [p_expand w]
  simp [sharedDot]

theorem swap_apply (F : Probes ℂ A (P → ℂ) C) (a : A) (z : C) (y : P → ℂ) :
    F a y z = sharedDot y (fun p => F a (pAxis p) z) := by
  conv_lhs => rw [p_expand y]
  simp [sharedDot,LinearMap.sum_apply,LinearMap.smul_apply]

omit [Fintype T] in
theorem g_conormal (F : Probes ℂ A (P → ℂ) C)
    {g0 g1 h0 h1 : A} (I : P → C) (W : Fin 3 → C) (Z : Option P → C)
    (es : Fin 3 → Coord T ≃ P) (lam : P → ℂ) (s : Option P → ℂ)
    (hLam : Function.Injective lam) (hs : Function.Injective s)
    (v : SharedVar P → ℂ) (hg : MarkKills es s lam v)
    (aI : Annihilates F (fun p => g1+lam p • g0) pAxis I)
    (aJ : Annihilates F (fun i => h0+s i • h1+sharedV v i • g0) (sharedRel v) Z)
    (hz : ∀ k i, Z (some (es k (0,i))) - W k ∈ Submodule.span ℂ (Set.range I))
    (htop : Submodule.span ℂ (Set.range I ∪ Set.range W) = ⊤) :
    (∀ y z, F g0 y z = 0) ∧ (∀ y z, F g1 y z = 0) := by
  have hi := plane_pivot_span F hLam aI p_axis_span
  have eqMark (k : Fin 3) (i : T) (a : P → ℂ) :
      F g0 a (Z (some (es k (0,i)))) = F g0 a (W k) :=
    sub_eq_zero.mp (by simpa using (hi a _ (hz k i)).1)
  have radial (p : P) (z : C) : F g1 (pAxis p) z = -(lam p * F g0 (pAxis p) z) :=
    radial_coordinate F aI p z
  have sumY : ∑ j, (1 : ℂ) • sharedRel v j = 0 := by
    funext p
    simpa [Finset.sum_apply] using shared_relation v p
  have mark (k : Fin 3) : ∀ p, F g0 (pAxis p) (W k)=0 := by
    let f : P → ℂ := fun p => F g0 (pAxis p) (W k)
    suffices f=0 from congrFun this
    apply hg k f
    · intro i
      have h := aJ.armA (some (es k (0,i))) g0
      rw [eqMark k i,swap_apply] at h
      exact h
    · intro i
      have h := aJ.armA (some (es k (0,i))) g1
      rw [swap_apply] at h
      simp only [sharedDot,radial,eqMark k i,mul_neg] at h
      simpa [sharedY,sharedRel,sharedDot,f,mul_left_comm,mul_comm,mul_assoc] using h
    · intro i
      let j := some (es k (0,i))
      have h := honest_velocity F hs aJ (fun _ => 1) sumY j
      simp only [←sub_smul,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
      refine (Finset.sum_congr rfl (fun j' _ => ?_)).trans h
      unfold j
      rw [eqMark k i,swap_apply]
      simp [f,div_eq_mul_inv]
      ring
  have hmain (y : P → ℂ) (z : C) : F g0 y z=0 := by
    have hz' : z ∈ Submodule.span ℂ (Set.range I ∪ Set.range W) := by
      rw [htop]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz'
    · rintro z (⟨i,rfl⟩ | ⟨k,rfl⟩)
      · exact (hi y _ (Submodule.subset_span ⟨i,rfl⟩)).1
      · rw [swap_apply]
        simp [sharedDot,mark]
    · simp
    · intro x y _ _ hx hy
      simp [hx,hy]
    · intro r x _ hx
      simp [hx]
  exact ⟨hmain,erase_second_pivot F aI p_axis_span hmain⟩

#print axioms g_conormal
end
end RectangularH3.OneSided
