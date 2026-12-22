import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RectangularH3.X2
open Module Submodule LinearMap
variable {K H : Type*} [Field K]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]

/-- A direct finite-dimensional construction for the fresh receiver
Out. Two ordinary complements suffice; no simultaneous generic
avoidance theorem or unrelated physical helper is imported. -/
theorem x2_fresh_receiver_out2113 (Ug GNext : Submodule K H)
    (d : ℕ) (hCap : finrank K (Ug ⊓ GNext : Submodule K H)+d≤finrank K Ug) :
    ∃ GOut : Submodule K H, GOut⊔Ug=⊤ ∧
      finrank K GOut=d+(finrank K H-finrank K Ug) ∧
      finrank K (Ug⊓GOut : Submodule K H)=d ∧
      Disjoint (Ug⊓GNext) (Ug⊓GOut) := by
  let C : Submodule K Ug := GNext.comap Ug.subtype
  have hC : finrank K C=finrank K (Ug⊓GNext : Submodule K H) := by
    rw [← Submodule.finrank_map_subtype_eq Ug C]
    change finrank K ((GNext.comap Ug.subtype).map Ug.subtype)=_
    rw [Submodule.map_comap_subtype]
  obtain ⟨D,hCD⟩ := Submodule.exists_isCompl C
  have hD := Submodule.finrank_add_eq_of_isCompl hCD
  have hdD : d≤finrank K D := by omega
  let v : Fin d → D := (Module.finBasis K D) ∘ Fin.castLE hdD
  have hv : LinearIndependent K v :=
    (Module.finBasis K D).linearIndependent.comp _ (Fin.castLE_injective hdD)
  let S₀ := Submodule.span K (Set.range v)
  let Sg := S₀.map D.subtype
  let S := Sg.map Ug.subtype
  have hS₀ : finrank K S₀=d := by
    change finrank K (Submodule.span K (Set.range v))=d
    rw [finrank_span_eq_card hv,Fintype.card_fin]
  have hS : finrank K S=d := by
    change finrank K ((S₀.map D.subtype).map Ug.subtype)=d
    rw [Submodule.finrank_map_subtype_eq,Submodule.finrank_map_subtype_eq,hS₀]
  have hSU : S≤Ug := by
    rintro x ⟨u,_,rfl⟩
    exact u.property
  have hCS : Disjoint (Ug⊓GNext) S := by
    apply Submodule.disjoint_def.mpr
    intro x hx hs
    obtain ⟨u,hu,rfl⟩ := hs
    obtain ⟨v',_,rfl⟩ := hu
    have hmem : (v' : Ug) ∈ C := hx.2
    have hz := Submodule.disjoint_def.mp hCD.disjoint (v' : Ug) hmem v'.property
    exact congrArg Subtype.val hz
  obtain ⟨Z,hUZ⟩ := Submodule.exists_isCompl Ug
  let Out := S⊔Z
  have hOU : Out⊔Ug=⊤ := by
    apply top_unique
    rw [← hUZ.sup_eq_top]
    exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
  have hRead : Ug⊓Out=S := by
    apply le_antisymm
    · intro x hx
      obtain ⟨s,hs,z,hz,rfl⟩ := Submodule.mem_sup.mp hx.2
      have hzU : z∈Ug := by
        have h := Ug.sub_mem hx.1 (hSU hs)
        simpa only [add_sub_cancel_left] using h
      have hz₀ := Submodule.disjoint_def.mp hUZ.disjoint z hzU hz
      simpa only [hz₀,add_zero] using hs
    · exact le_inf hSU le_sup_left
  have hDOut : finrank K Out=d+(finrank K H-finrank K Ug) := by
    have hVol := Submodule.finrank_sup_add_finrank_inf_eq Out Ug
    rw [hOU,finrank_top,inf_comm Out Ug,hRead,hS] at hVol
    have hUle := Submodule.finrank_le Ug
    omega
  refine ⟨Out,hOU,hDOut,?_,?_⟩
  · rwa [hRead]
  · rwa [hRead]

#print axioms x2_fresh_receiver_out2113
end RectangularH3.X2
