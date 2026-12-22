import HigherActualT0JoinedKernelRelink1300
import HigherActualCoreExtension

namespace RectangularH3.LowDeficit
open Module RectangularH3.FiveCorePoles.Cotangent

/-- The first private blocks and common-projection row in HIGHER §3.
The pure products are a basis of the same literal row-sum kernel that
the later actual edge-append theorem takes as input. -/
theorem higher_actual_initial_core_labels1226
    {I Y D : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup D] [Module ℂ D]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (H : ∀ i, Y →ₗ[ℂ] V i) (P : Y →ₗ[ℂ] D)
    (hP : Function.Surjective P) (hd : ∀ i, finrank ℂ Y = finrank ℂ (V i))
    (hH : ∀ i, Function.Injective ((H i).comp (LinearMap.ker P).subtype)) :
    ∃ F : ∀ i, Y ≃ₗ[ℂ] V i,
      let Q := higherRowSum (Sum.elim
        (fun i => ((LinearMap.single ℂ V i).comp (F i).toLinearMap).prod
          (0 : Y →ₗ[ℂ] D))
        (fun _ : Unit => (LinearMap.pi H).prod P))
      Function.Surjective Q ∧
      ∃ B : Basis (Fin (finrank ℂ (LinearMap.ker P))) ℂ (LinearMap.ker Q),
        ∀ j, ∃ (x : I ⊕ Unit → ℂ) (y : Y), (B j).val = thirdPureRow x y := by
  classical
  obtain ⟨F,hOnto,hKernel⟩ := higher_initial_actual_core H P hP hd hH
  refine ⟨F,?_⟩
  dsimp only
  let G : I ⊕ Unit → Y →ₗ[ℂ] (∀ i, V i) × D := Sum.elim
    (fun i => ((LinearMap.single ℂ V i).comp (F i).toLinearMap).prod 0)
    (fun _ => (LinearMap.pi H).prod P)
  let Q := higherRowSum G
  have hQ (f : I ⊕ Unit → Y) :
      Q f = ((fun i => F i (f (.inl i)) + H i (f (.inr ()))),P (f (.inr ()))) := by
    unfold Q higherRowSum
    rw [LinearMap.sum_apply,Fintype.sum_sum_type]
    rw [Fintype.sum_unique (ι := Unit)]
    change (∑ i, (Pi.single i (F i (f (.inl i))),0)) +
      ((fun i => H i (f (.inr ()))),P (f (.inr ()))) = _
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.fst_sum]
      funext i
      change (∑ j, Pi.single j (F j (f (.inl j)))) i + H i (f (.inr ())) =
        F i (f (.inl i)) + H i (f (.inr ()))
      have he : (∑ j, Pi.single j (F j (f (.inl j)))) i = F i (f (.inl i)) := by
        rw [Finset.sum_apply,Finset.sum_eq_single i]
        · simp
        · intro j _ ne
          exact Pi.single_eq_of_ne ne.symm _
        · simp
      rw [he]
    · simp [Prod.snd_sum]
  change Function.Surjective Q ∧ _
  refine ⟨fun v => ?_,?_⟩
  · obtain ⟨⟨w,u⟩,hu⟩ := hOnto v
    exact ⟨Sum.elim w (fun _ => u),(hQ _).trans hu⟩
  have hKer (f : I ⊕ Unit → Y) :
      Q f = 0 ↔ P (f (.inr ())) = 0 ∧ ∀ i, f (.inl i) = - f (.inr ()) := by
    rw [hQ,Prod.ext_iff]
    simp only [Prod.fst_zero,Prod.snd_zero,funext_iff,Pi.zero_apply]
    exact hKernel _ _
  let E : LinearMap.ker P ≃ₗ[ℂ] LinearMap.ker Q :=
    { toFun := fun y => ⟨Sum.elim (fun _ => -y.val) (fun _ => y.val),
        (hKer _).mpr ⟨y.property,fun _ => rfl⟩⟩
      invFun := fun f => ⟨f.val (.inr ()),((hKer f.val).mp f.property).1⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro f
        apply Subtype.ext
        funext i
        rcases i with i|⟨⟩
        · exact (((hKer f.val).mp f.property).2 i).symm
        · rfl
      map_add' := by
        intro u v
        apply Subtype.ext
        funext i
        rcases i with i|⟨⟩
        · exact neg_add _ _
        · rfl
      map_smul' := by
        intro d u
        apply Subtype.ext
        funext i
        rcases i with i|⟨⟩
        · exact (smul_neg _ _).symm
        · rfl }
  let B := Module.finBasis ℂ (LinearMap.ker P)
  refine ⟨B.map E,fun j => ⟨Sum.elim (fun _ => -1) (fun _ => 1),(B j).val,?_⟩⟩
  rw [Basis.map_apply]
  funext i
  rcases i with i|⟨⟩
  · exact (neg_one_smul ℂ (B j).val).symm
  · exact (one_smul ℂ (B j).val).symm

#print axioms higher_actual_initial_core_labels1226
end RectangularH3.LowDeficit
