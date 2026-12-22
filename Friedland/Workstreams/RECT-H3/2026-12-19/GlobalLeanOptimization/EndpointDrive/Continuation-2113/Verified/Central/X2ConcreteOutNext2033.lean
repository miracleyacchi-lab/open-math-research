import X2FixedOutgoingReceiver2033

namespace RectangularH3.X2
open Module Submodule LinearMap

variable {K H E V : Type*} [Field K] [Infinite K]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup V] [Module K V]

/-- Construct i.Out = g.Next from the actual projected N on the same
primary bank. The kernel is literally N in the original source labels.
The two spanning conditions are independent requirements and both hold. -/
theorem x2_concrete_out_next2033 (Ui Ug : Submodule K H)
    (N : Submodule K E) (J : E →ₗ[K] H) (hJ : Function.Injective J)
    (hU : J.range = Ui) (P : H →ₗ[K] V) (hP : P.ker = Ug)
    (Y : E →ₗ[K] V) (hY : P.comp J = Y)
    (hRank : finrank K Ui ≤ finrank K Ug + finrank K (N.map Y)) :
    ∃ O : Submodule K H,
      finrank K O = finrank K N + (finrank K H - finrank K Ui) ∧
      (O.mkQ.comp J).ker = N ∧ O ⊔ Ui = ⊤ ∧ O ⊔ Ug = ⊤ := by
  let S := N.map J
  have hS : S ≤ Ui := by
    rintro x ⟨y,_,rfl⟩
    rw [← hU]
    exact LinearMap.mem_range_self J y
  have hSM : S.map P = N.map Y := by
    change (N.map J).map P = _
    rw [← Submodule.map_comp,hY]
  let A : Submodule K H := Ug ⊔ S
  let L := P.comp A.subtype
  have hLK : L.ker = Ug.comap A.subtype := by
    change (P.comp A.subtype).ker = _
    rw [LinearMap.ker_comp,hP]
  have hKR : finrank K L.ker = finrank K Ug := by
    rw [hLK,← Submodule.finrank_map_subtype_eq A]
    rw [Submodule.map_comap_subtype,inf_of_le_right (le_sup_left : Ug ≤ A)]
  have hMP : Ug.map P = ⊥ := by
    apply le_antisymm _ bot_le
    rintro z ⟨x,hx,rfl⟩
    change P x = 0
    rw [← hP] at hx
    exact hx
  have hLR : L.range = N.map Y := by
    change (P.comp A.subtype).range = _
    rw [LinearMap.range_comp,Submodule.range_subtype]
    change (Ug ⊔ S).map P = _
    rw [Submodule.map_sup,hMP,bot_sup_eq,hSM]
  have hA := L.finrank_range_add_finrank_ker
  rw [hKR,hLR] at hA
  have ht : finrank K Ui ≤ finrank K A := by omega
  obtain ⟨O,_,hO,hI,hUi,hUg⟩ := x2_fixed_outgoing_receiver2033 Ui Ug S hS ht
  have hSN : finrank K S = finrank K N :=
    (Submodule.equivMapOfInjective J hJ N).finrank_eq.symm
  rw [hSN] at hO
  refine ⟨O,hO,?_,hUi,hUg⟩
  ext x
  change (Submodule.Quotient.mk (J x) : H ⧸ O) = 0 ↔ x ∈ N
  rw [Submodule.Quotient.mk_eq_zero]
  have hxU : J x ∈ Ui := hU ▸ LinearMap.mem_range_self J x
  constructor
  · intro hx
    have hi : J x ∈ O ⊓ Ui := ⟨hx,hxU⟩
    rw [hI] at hi
    obtain ⟨y,hy,hxy⟩ := hi
    exact hJ hxy ▸ hy
  · intro hx
    have hi : J x ∈ S := ⟨x,hx,rfl⟩
    rw [← hI] at hi
    exact hi.1

#print axioms x2_concrete_out_next2033
end RectangularH3.X2
