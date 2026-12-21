import G29OneTargetActualPropagation
import G29OneTargetNextQuotient
import G29OneTargetKernelBudget
import G29OneTargetAllocationFacts

namespace RectangularH3.G29OneTarget
open Matrix

abbrev YBank (i : Fin 25) := Fin (M i.val) → (Fin 47 → ℂ)
abbrev CoefI (i : Fin 25) := Fin (M i.val)
abbrev VecK (g : Fin 25) := Fin (K g.val) → ℂ
abbrev FrameF (i j : Fin 25) := Matrix (Fin (47-M j.val)) (CoefI i) ℂ
abbrev KernelD (i j : Fin 25) := Fin (M i.val-(47-M j.val))
abbrev FrameN (i j : Fin 25) := Matrix (CoefI i) (KernelD i j) ℂ

theorem bank_independent_of_columnMap {i : Fin 25} (Y : YBank i)
    (h : Function.Injective (columnMap Y)) : LinearIndependent ℂ Y := by
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  change Function.Injective (fun z => Fintype.linearCombination ℂ Y z)
  simpa only [Fintype.linearCombination_apply, columnMap, LinearMap.coe_mk,
    AddHom.coe_mk] using h

theorem section_matrix_injective {k m : Nat} (hk : k≤m) :
    ∃ S : Matrix (Fin m) (Fin k) ℂ, Function.Injective S.mulVec := by
  classical
  let e : Fin k ↪ Fin m := ⟨Fin.castLE hk,
    fun a b h => Fin.ext (congrArg (fun j : Fin m => j.val) h)⟩
  let S : Matrix (Fin m) (Fin k) ℂ := Matrix.of fun i j => if i=e j then 1 else 0
  refine ⟨S,fun x y h => funext fun q => ?_⟩
  have hr (u : Fin k → ℂ) : S.mulVec u (e q) = u q := by
    unfold Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single q]
    · simp [S]
    · intro j _ hj
      simp [S, show e q ≠ e j from fun h => hj (e.injective h).symm]
    · simp
  simpa only [hr] using congrFun h (e q)

/-- The exact physical step used along the fixed receiver's reverse cyclic
induction. All dimensional and existence obligations for F and its kernel
are discharged here. Only the concrete group/filler coefficient package
matching the frozen source certificate is supplied by the caller. -/
theorem choose_physical_g29_stage {A : Type*} [Fintype A]
    (g i j : Fin 25) (P : (Fin 47 → ℂ) →ₗ[ℂ] VecK g)
    (Yn : YBank j)
    (hYn : Function.Injective (columnMap Yn))
    (hp : Function.Surjective (fun w => P (columnMap Yn w)))
    (n m : A → Nat) (old : ∀ a, Fin (n a) → VecK g)
    (ho : ∀ a, LinearIndependent ℂ (old a))
    (hfit : ∀ a, n a+m a≤K g.val)
    (coef : FrameN i j → ∀ a, Fin (m a) → CoefI i → ℂ)
    (hc : ∀ (F : FrameF i j) (N : FrameN i j),
      (∀ e : Fin (47-M j.val) ↪ CoefI i,
        Function.Injective (F.submatrix id e).mulVec) →
      Function.Injective N.mulVec →
      (∀ v, F.mulVec (N.mulVec v) = 0) →
      ∀ a, LinearIndependent ℂ (coef N a)) :
    ∃ (Y : YBank i) (F : FrameF i j) (N : FrameN i j)
      (Q : (Fin 47 → ℂ) →ₗ[ℂ] (Fin (47-M j.val) → ℂ)),
      Function.Injective (columnMap Y) ∧
      Function.Surjective (fun w => P (columnMap Y w)) ∧
      Q.ker = Submodule.span ℂ (Set.range Yn) ∧
      (∀ x, Q (columnMap Y x) = F.mulVec x) ∧
      (∀ x, F.mulVec x=0 ↔ ∃ w, N.mulVec w=x) ∧
      Function.Injective N.mulVec ∧
      (∀ e : Fin (47-M j.val) ↪ CoefI i, Function.Injective (F.submatrix id e).mulVec) ∧
      (∀ a, LinearIndependent ℂ (Fin.append (old a)
        (fun w => P (columnMap Y (coef N a w))))) := by
  obtain ⟨Q,Y0,hQ,_,hF⟩ := native_next_quotient_full_spark (n := M i.val) Yn
    (bank_independent_of_columnMap _ hYn)
  let F : FrameF i j := Matrix.of fun l t => Q (Y0 t) l
  have hF' (e : Fin (47-M j.val) ↪ CoefI i) :
      Function.Injective (F.submatrix id e).mulVec := hF e
  have hk : 47-M j.val≤M i.val := by
    rcases (cyclic_dimensions i).1 with hi|hi <;>
      rcases (cyclic_dimensions j).1 with hj|hj <;> omega
  obtain ⟨N,hN,hkN⟩ := native_kernel_budget F (full_spark_surj hk F hF')
  have hNk : Fintype.card (KernelD i j) ≤ K g.val := by
    simp only [KernelD,Fintype.card_fin]
    rcases (cyclic_dimensions i).1 with hi|hi <;>
      rcases (cyclic_dimensions j).1 with hj|hj <;>
        rcases (cyclic_dimensions g).2.1 with hg|hg <;> omega
  have hn (t : CoefI j) : Q (Yn t)=0 := by
    apply LinearMap.mem_ker.mp
    rw [hQ]
    exact Submodule.subset_span ⟨t,rfl⟩
  have hcap : K g.val≤M i.val := by
    rcases (cyclic_dimensions i).1 with hi|hi <;>
        rcases (cyclic_dimensions g).2.1 with hg|hg <;> omega
  obtain ⟨S,hS⟩ := section_matrix_injective hcap
  have hker (x : CoefI i → ℂ) : Q (columnMap Y0 x)=0 → ∃ w, N.mulVec w=x := by
    rw [columnMap_eq_mulVec]
    exact (hkN x).mp
  obtain ⟨Y,hEq,hY,hPY,hocc⟩ := choose_actual_donor_with_propagation
    P Q Yn Y0 hn hp n m old (coef N) ho
      (hc F N hF' hN (fun w => (hkN _).mpr ⟨w,rfl⟩)) hfit S hS N hN hNk hker
  refine ⟨Y,F,N,Q,hY,hPY,hQ,?_,hkN,hN,hF',hocc⟩
  intro x
  rw [columnMap_eq_mulVec]
  congr 1
  funext l t
  exact congrFun (hEq t) l

#print axioms choose_physical_g29_stage
end RectangularH3.G29OneTarget
