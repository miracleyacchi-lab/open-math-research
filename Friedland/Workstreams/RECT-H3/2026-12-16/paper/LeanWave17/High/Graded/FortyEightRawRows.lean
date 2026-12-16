import FortyEightGraded
import FortyEightIncidence

/-! View a common moving quotient as a map out of unspecialized blocks. -/
namespace RectangularH3.FortyEight
open Module
noncomputable section
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V] {b : ℕ}

def rawRows (b : ℕ) (x : I → V) (A : Matrix I J K) :
    Submodule K (Fin b → J → V) :=
  Submodule.span K (Set.range fun t : Fin b × I =>
    (Pi.single t.1 (fun k : J => A t.2 k • x t.2) : Fin b → J → V))

theorem split_rawRows (b : ℕ) (x : I → V) (A : Matrix I J K) :
    Split (rawRows b x A) := by
  intro w hw j
  let p : (Fin b → J → V) →ₗ[K] (Fin b → J → V) :=
    (LinearMap.single K (fun _ : Fin b => J → V) j).comp (LinearMap.proj j)
  have h : rawRows b x A ≤ (rawRows b x A).comap p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨l,i⟩,rfl⟩
    change (Pi.single j ((Pi.single l (fun k => A i k • x i) : Fin b → J → V) j) :
      Fin b → J → V) ∈ rawRows b x A
    by_cases he : j = l
    · subst l
      rw [Pi.single_eq_same]
      exact Submodule.subset_span ⟨(j,i), rfl⟩
    · rw [Pi.single_eq_of_ne he,Pi.single_zero]
      exact Submodule.zero_mem _
  exact h hw

variable (S : Submodule K (Fin b → V))

def quotientRows (J : Type*) : (Fin b → J → V) →ₗ[K] (J → ((Fin b → V) ⧸ S)) :=
  LinearMap.pi fun k => S.mkQ.comp
    ({ toFun := fun u j => u j k, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : (Fin b → J → V) →ₗ[K] (Fin b → V))

theorem mem_quotientRows (u : Fin b → J → V) :
    u ∈ LinearMap.ker (quotientRows S J) ↔ ∀ k, (fun j => u j k) ∈ S := by
  rw [LinearMap.mem_ker,funext_iff]
  exact forall_congr' fun k => Submodule.Quotient.mk_eq_zero S

theorem map_rawRows (x : I → V) (A : Matrix I J K) :
    (rawRows b x A).map (quotientRows S J) = incidence S x A := by
  unfold rawRows incidence
  rw [Submodule.map_span, ← Set.range_comp]
  congr 2
  funext t k
  change S.mkQ (fun j => (Pi.single t.1 (fun l => A t.2 l • x t.2) :
    Fin b → J → V) j k) = A t.2 k • S.mkQ (Pi.single t.1 (x t.2))
  rw [← map_smul]
  congr 1
  funext j
  by_cases he : j = t.1
  · subst j
    rw [Pi.single_eq_same,Pi.smul_apply,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne he,Pi.smul_apply,Pi.single_eq_of_ne he,smul_zero]
    rfl

#print axioms split_rawRows
#print axioms mem_quotientRows
#print axioms map_rawRows
end
end RectangularH3.FortyEight
