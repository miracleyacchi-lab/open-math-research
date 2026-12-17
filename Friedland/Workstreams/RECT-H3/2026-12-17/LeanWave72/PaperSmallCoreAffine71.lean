import PaperSmallCoreJoint67
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
section
variable {Y V D : Type*} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]

theorem slotInc_scale71 (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (t : ℂ) (i : Fin 6) (y : Y) :
    slotInc67 S (fun j => t • Δ j) i y = t • slotInc67 S Δ i y := by
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem coreAt_affine71 (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (x : ℕ → ℂ) (y : Y) (t : ℂ) :
    coreAt67 A P S (fun j => t • Δ j) x y =
      coreAt67 A P S (fun _ => 0) x y +
        t • (coreAt67 A P S Δ x y - coreAt67 A P S (fun _ => 0) x y) := by
  have h0 (i : Fin 6) : slotInc67 S (fun _ => 0) i y = 0 := by
    have hh := slotInc_scale71 S Δ 0 i y
    simpa only [zero_smul] using hh
  let Bs := ∑ i : Fin 6, x i.val • A i y
  let Ds := ∑ i : Fin 6, x i.val • slotInc67 S Δ i y
  have hsum : (∑ i : Fin 6,x i.val • (t • slotInc67 S Δ i y)) = t • Ds := by
    change _ = t • (∑ i : Fin 6, x i.val • slotInc67 S Δ i y)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)
  apply Prod.ext
  · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, coreAt_fst67,LinearMap.add_apply,h0,
      add_zero,slotInc_scale71,smul_add,Finset.sum_add_distrib,hsum]
    change Bs+t • Ds=Bs+t • (Bs+Ds-Bs)
    rw [add_sub_cancel_left]
  · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_sub, coreAt_snd67,sub_self,smul_zero,add_zero]

end
#print axioms coreAt_affine71
end RectangularH3.Paper.SmallSeam
