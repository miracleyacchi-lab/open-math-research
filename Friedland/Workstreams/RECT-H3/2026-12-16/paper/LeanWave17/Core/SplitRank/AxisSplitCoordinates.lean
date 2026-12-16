import AxisUniformGrid
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-! Coordinate bound on alternating tests. No freeness assumption on
the configuration, no imported exterior algebra normalization. -/
namespace RectangularH3.AxisGraph.Split
open Module
noncomputable section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
variable [Module.Finite ℂ V] {s : ℕ}

abbrev Alt (V : Type) [AddCommGroup V] [Module ℂ V] (s : ℕ) :=
  V [⋀^Fin s]→ₗ[ℂ] ℂ
abbrev Index (n s : ℕ) := {S : Finset (Fin n) // S.card = s}

def ordered {n : ℕ} (S : Index n s) : Fin s → Fin n := S.val.orderEmbOfFin S.property

theorem reorder {n : ℕ} (v : Fin s → Fin n) (h : Function.Injective v) :
    ∃ S : Index n s, ∃ σ : Equiv.Perm (Fin s), v = ordered S ∘ σ := by
  classical
  let T := Finset.univ.image v
  have ht : T.card=s := by rw [Finset.card_image_of_injective _ h,Finset.card_univ,Fintype.card_fin]
  let S : Index n s := ⟨T,ht⟩
  let e := T.orderIsoOfFin ht
  let f (i : Fin s) : ↥T := ⟨v i,Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
  have hf : Function.Injective f := fun _ _ hh => h (congrArg Subtype.val hh)
  let σ : Equiv.Perm (Fin s) := Equiv.ofBijective (e.symm ∘ f)
    ((e.symm.injective.comp hf).bijective_of_finite)
  refine ⟨S,σ,?_⟩
  funext i
  exact (congrArg Subtype.val (e.apply_symm_apply (f i))).symm

def coords (b : Basis (Fin (finrank ℂ V)) ℂ V) :
    Alt V s →ₗ[ℂ] (Index (finrank ℂ V) s → ℂ) where
  toFun F S := F (b ∘ ordered S)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bound_alt (F : I → Alt V s) (h : LinearIndependent ℂ F) :
    Fintype.card I ≤ (finrank ℂ V).choose s := by
  let b := finBasis ℂ V
  have hi : Function.Injective (coords (s:=s) b) := by
    intro f g hfg
    apply b.ext_alternating
    intro v hv
    obtain ⟨S,σ,rfl⟩ := reorder v hv
    have ht : f (b ∘ ordered S) = g (b ∘ ordered S) := congrFun hfg S
    change f ((b ∘ ordered S) ∘ σ) = g ((b ∘ ordered S) ∘ σ)
    rw [f.map_perm,g.map_perm,ht]
  have he := (h.map' _ (LinearMap.ker_eq_bot.mpr hi)).fintype_card_le_finrank
  simpa only [Module.finrank_pi,Index,Fintype.card_finset_len,Fintype.card_fin] using he

#print axioms bound_alt
end
end RectangularH3.AxisGraph.Split
