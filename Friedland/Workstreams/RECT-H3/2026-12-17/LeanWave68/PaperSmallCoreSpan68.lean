import PaperSmallCoreHead68
open scoped BigOperators
namespace RectangularH3.Paper.SmallSeam
open Module
section
variable {Y V D J : Type*} [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup D] [Module ℂ D]

def IsCorePure (v : Fin 6 → Y) : Prop :=
  ∃ (x : Fin 6 → ℂ) (y : Y), v = fun i => x i • y

theorem tail_eval68 (i k : Fin 4) (lam : ℂ) (y : Y) :
    coreTailRadial68 i lam y k.succ.succ = if k=i then y else 0 := by
  have h0 : k.succ.succ ≠ (0 : Fin 6) := by
    intro h
    have hh := congrArg Fin.val h
    change k.val+1+1=0 at hh
    omega
  have h1 : k.succ.succ ≠ (1 : Fin 6) := by
    intro h
    have hh := congrArg Fin.val h
    change k.val+1+1=1 at hh
    omega
  by_cases h : k=i
  · subst k
    simp [coreTailRadial68,Pi.single_eq_of_ne h1]
  · simp [coreTailRadial68,h,Pi.single_eq_of_ne h1]

theorem core_kernel_pure_span68 [Fintype J]
    (A : Fin 6 → Y →ₗ[ℂ] V) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ V) (Δ : ∀ i : Fin 5,Y →ₗ[ℂ] S i)
    (h0 : Function.Injective (A 0+slotInc67 S Δ 0)) (hA : ∀ y, P y=0 → A 0 y=A 1 y)
    (b : Fin 4 → Basis J ℂ Y) (eig : Fin 4 → J → ℂ)
    (hE : ∀ i j,
      (A i.succ.succ+slotInc67 S Δ i.succ.succ) (b i j)-(A 1+slotInc67 S Δ 1) (b i j) =
        eig i j • (A 0+slotInc67 S Δ 0) (b i j)) :
    LinearMap.ker (axisCoreMap67 A P S Δ) =
      Submodule.span ℂ {v | v ∈ LinearMap.ker (axisCoreMap67 A P S Δ) ∧ IsCorePure v} := by
  classical
  let W := Submodule.span ℂ {v | v ∈ LinearMap.ker (axisCoreMap67 A P S Δ) ∧ IsCorePure v}
  have hW : W ≤ LinearMap.ker (axisCoreMap67 A P S Δ) :=
    Submodule.span_le.mpr (fun _ hv => hv.1)
  refine le_antisymm ?_ hW
  intro u hu
  let T : Fin 4 → Y → Fin 6 → Y := fun i y =>
    ∑ j, (b i).repr y j • coreTailRadial68 i (eig i j) (b i j)
  have hT (i : Fin 4) (y : Y) : T i y ∈ W := by
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨coreTailRadial_kernel68 A P S Δ i (eig i j) (b i j) (hE i j),?_⟩
    obtain ⟨x,hx⟩ := coreTailRadial_pure68 i (eig i j) (b i j)
    exact ⟨x,b i j,hx⟩
  have hEval (i k : Fin 4) (y : Y) : (T i y) k.succ.succ = if k=i then y else 0 := by
    simp only [T,Finset.sum_apply,Pi.smul_apply,tail_eval68]
    by_cases h : k=i
    · simp [h]
    · simp [h]
  let s : Fin 6 → Y := ∑ i : Fin 4, T i (u i.succ.succ)
  have hs : s ∈ W := W.sum_mem fun i _ => hT i _
  let q := u-s
  have hq : q ∈ LinearMap.ker (axisCoreMap67 A P S Δ) :=
    (LinearMap.ker _).sub_mem hu (hW hs)
  have ht (k : Fin 4) : q k.succ.succ=0 := by
    change u k.succ.succ - (∑ i : Fin 4, T i (u i.succ.succ)) k.succ.succ=0
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · rw [hEval,if_pos rfl,sub_self]
    · intro i _ hi
      rw [hEval,if_neg (Ne.symm hi)]
    · intro hi
      exact (hi (Finset.mem_univ k)).elim
  obtain ⟨hp,he⟩ := core_head_residual68 A P S Δ h0 hA q hq ht
  have hHead (y : Y) (hy : P y=0) : coreHeadRadial68 y ∈ W := by
    apply Submodule.subset_span
    obtain ⟨x,hx⟩ := coreHeadRadial_pure68 y
    exact ⟨coreHeadRadial_kernel68 A P S Δ hA y hy,x,y,hx⟩
  have hqW : q ∈ W := he.symm ▸ hHead (q 1) hp
  have hsum := W.add_mem hqW hs
  change u-s+s ∈ W at hsum
  rwa [sub_add_cancel] at hsum
end
#print axioms core_kernel_pure_span68
end RectangularH3.Paper.SmallSeam
