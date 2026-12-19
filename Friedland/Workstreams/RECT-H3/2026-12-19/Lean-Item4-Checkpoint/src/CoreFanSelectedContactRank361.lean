import CoreFanSelectedVelocity360

/-! Exact selected contact rank after restoring actual scalar relations to
selected physical radials. No independence of independently sampled Jᵢ
is used; the only independent families are the actual marked vectors. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module
open scoped TensorProduct BigOperators

theorem fan_selected_velocity_tests361
    {K W I : Type*} [Field K] [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module K W]
    {N : I → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
    (Q : ∀ i, W →ₗ[K] N i) (y : I → W)
    (hy : ∀ i, Q i (y i)=0)
    (hInd : ∀ i, LinearIndependent K (fun j : {j : I // j≠i} => Q i (y j))) :
    ∃ test : ∀ (i j : I), j≠i → Module.Dual K W,
      (∀ i j h k, test i j h (y k)=if j=k then 1 else 0) ∧
      (∀ i j h (z : W), Q i z=0 → test i j h z=0) := by
  classical
  choose d hd using fun i => fan_contact_tensor_coords286 (hInd i)
  let test (i j : I) (h : j≠i) : Module.Dual K W := (d i ⟨j,h⟩).comp (Q i)
  refine ⟨test,?_,?_⟩
  · intro i j hj k
    by_cases hk : k=i
    · subst k
      simp [test,hy,hj]
    · exact (hd i ⟨j,hj⟩ ⟨k,hk⟩).trans (by simp)
  · intro i j h z hz
    simp [test,hz]

theorem fan_selected_contact_rank361
    {K V W I : Type*} [Field K] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {C N : I → Type*}
    [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)] [∀ i, FiniteDimensional K (C i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
    (x : I → V) (y : I → W)
    (U : ∀ i, C i →ₗ[K] V) (V' : ∀ i, C i →ₗ[K] W)
    (hPair : ∀ i, Function.Injective ((U i).prod (V' i)))
    (hX : LinearIndependent K x) (hY : LinearIndependent K y)
    (gx : I → Module.Dual K V) (gy : I → Module.Dual K W)
    (hx : ∀ i, gx i (x i)=1) (hy : ∀ i, gy i (y i)=1)
    (hxz : ∀ i z, gx i (U i z)=0) (hyz : ∀ i z, gy i (V' i z)=0)
    (Q : ∀ i, W →ₗ[K] N i)
    (hRad : ∀ i, Q i (y i)=0)
    (hVel : ∀ i z, Q i (V' i z)=0)
    (hInd : ∀ i, LinearIndependent K (fun j : {j : I // j≠i} => Q i (y j)))
    (R : Submodule K (V ⊗[K] W))
    (D : Submodule K ((V ⊗[K] W) ⧸ R))
    (hContact : ∀ (i : I) (z : C i),
      R.mkQ (U i z ⊗ₜ[K] y i + x i ⊗ₜ[K] V' i z) ∈ D)
    (hNoOutside : ∀ f : ∀ i, C i,
      (∑ i, (U i (f i) ⊗ₜ[K] y i + x i ⊗ₜ[K] V' i (f i))) ∈ R →
      ∃ s : I → K, (∑ i, (U i (f i) ⊗ₜ[K] y i + x i ⊗ₜ[K] V' i (f i))) =
        ∑ i, s i • (x i ⊗ₜ[K] y i)) :
    (∑ i, finrank K (C i))≤finrank K D := by
  classical
  obtain ⟨px,hpx⟩ := fan_contact_tensor_coords286 hX
  obtain ⟨py,hpy⟩ := fan_contact_tensor_coords286 hY
  obtain ⟨test,htest,hvtest⟩ := fan_selected_velocity_tests361 Q y hRad hInd
  let F : (∀ i, C i) →ₗ[K] V ⊗[K] W :=
    ∑ i, ((((TensorProduct.mk K V W).flip (y i)).comp (U i)) +
      ((TensorProduct.mk K V W (x i)).comp (V' i))).comp (LinearMap.proj i)
  have hF (z : ∀ i, C i) : F z = ∑ i, (U i (z i) ⊗ₜ[K] y i + x i ⊗ₜ[K] V' i (z i)) := by
    simp [F,LinearMap.flip_apply]
  let qF := R.mkQ.comp F
  let fD : (∀ i, C i) →ₗ[K] D := qF.codRestrict D (by
    intro z
    change R.mkQ (F z) ∈ D
    rw [hF,map_sum]
    exact D.sum_mem fun i _ => hContact i (z i))
  have hInj : Function.Injective fD := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    have hq : R.mkQ (F f)=0 := congrArg Subtype.val hf
    have hR : F f∈R := by simpa using hq
    rw [hF] at hR
    obtain ⟨s,hs⟩ := hNoOutside f hR
    obtain ⟨hu,hv⟩ := fan_selected_actual_velocity_zero360
      x (fun i => U i (f i)) y (fun i => V' i (f i)) s px py hpx hpy gx gy
      (fun i => ⟨hx i,hxz i (f i)⟩) (fun i => ⟨hy i,hyz i (f i)⟩)
      test htest (fun i j h => hvtest i j h _ (hVel i (f i))) hs
    funext i
    apply hPair i
    exact Prod.ext ((hu i).trans (map_zero (U i)).symm)
      ((hv i).trans (map_zero (V' i)).symm)
  simpa only [Module.finrank_pi_fintype] using
    LinearMap.finrank_le_finrank_of_injective hInj

#print axioms fan_selected_velocity_tests361
#print axioms fan_selected_contact_rank361
end RectangularH3.FortyEight.SmallWide
