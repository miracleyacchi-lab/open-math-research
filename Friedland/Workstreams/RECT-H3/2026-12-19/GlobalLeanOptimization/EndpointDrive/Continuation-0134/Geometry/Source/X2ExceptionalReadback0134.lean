import X2ExceptionalDonor0134

/-! The same exceptional-donor projection gives the two rank statements
of (77). Read them on the original coefficient banks and retain the
kernel exactly, even when the rejected directions have positive rank. -/
namespace RectangularH3.X2

open LinearMap
variable {k E V B : Type*} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  [FiniteDimensional k E] [FiniteDimensional k V] [FiniteDimensional k B]

omit [FiniteDimensional k V] in
private theorem rank_read_basic_0134 (Y : E →ₗ[k] V) (basic S T : Submodule k E)
    (hT : T ≤ basic) (hY : LinearMap.ker (Y.comp basic.subtype) = S.comap basic.subtype) :
    Module.finrank k (T.map Y) + Module.finrank k (T ⊓ S : Submodule k E) =
      Module.finrank k T := by
  have hker :
      LinearMap.ker (Y.comp T.subtype) = (T ⊓ S : Submodule k E).comap T.subtype := by
    ext x
    let b : basic := ⟨x,hT x.2⟩
    constructor
    · intro hx
      have hxb : b ∈ LinearMap.ker (Y.comp basic.subtype) := hx
      rw [hY] at hxb
      exact ⟨x.2,hxb⟩
    · intro hx
      have hxb : b ∈ S.comap basic.subtype := hx.2
      rw [← hY] at hxb
      exact hxb
  have hh := (Y.comp T.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,hker,
    (Submodule.comapSubtypeEquivOfLe (inf_le_left : T ⊓ S ≤ T)).finrank_eq] at hh
  exact hh

theorem exceptional_donor_on_three_banks_0134
    (U : Submodule k B) (P : B →ₗ[k] V)
    (basic W S D₀W DstarW : Submodule k E)
    (hP : Function.Surjective (P.comp U.subtype))
    (hW : W ≤ basic) (hS : S ≤ basic) (hdis : Disjoint W S)
    (h₀ : D₀W ≤ basic) (hStar : DstarW ≤ basic)
    (hdis₀ : Disjoint D₀W S) (hStarS : S ≤ DstarW)
    (hDim : Module.finrank k (E ⧸ W) = Module.finrank k (B ⧸ U))
    (hsmall : Module.finrank k basic - Module.finrank k S ≤ Module.finrank k V)
    (hlarge : Module.finrank k V ≤ Module.finrank k E - Module.finrank k S) :
    ∃ J : E →ₗ[k] B, Function.Injective J ∧ Function.Surjective (P.comp J) ∧
      U ⊓ LinearMap.range J = W.map J ∧ S.map J ≤ LinearMap.ker P ∧
      Module.finrank k ((basic.map J).map P) =
        Module.finrank k basic - Module.finrank k S ∧
      Module.finrank k ((D₀W.map J).map P) = Module.finrank k D₀W ∧
      Module.finrank k ((DstarW.map J).map P) =
        Module.finrank k DstarW - Module.finrank k S := by
  obtain ⟨J,hJ,hY,hWJ,hSJ,hKer,hB⟩ :=
    exceptional_actual_donor_0134 U P basic W S hP hW hS hdis hDim hsmall hlarge
  have hR₀ := rank_read_basic_0134 (P.comp J) basic S D₀W h₀ hKer
  have hRS := rank_read_basic_0134 (P.comp J) basic S DstarW hStar hKer
  rw [hdis₀.eq_bot, finrank_bot, Nat.add_zero] at hR₀
  rw [inf_eq_right.mpr hStarS] at hRS
  refine ⟨J,hJ,hY,hWJ,hSJ,hB,?_,?_⟩
  · rwa [← Submodule.map_comp]
  · rw [← Submodule.map_comp]
    exact Nat.eq_sub_of_add_eq hRS

#print axioms exceptional_donor_on_three_banks_0134
end RectangularH3.X2
