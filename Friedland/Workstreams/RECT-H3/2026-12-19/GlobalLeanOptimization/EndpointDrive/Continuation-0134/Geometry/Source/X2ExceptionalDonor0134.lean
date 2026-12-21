import X2ExceptionalFrame0134
import X2ExceptionalBasic0134

/-! V24 §8.51 exceptional branch. Keep the previous donor's actual space
U_i and the recipient's quotient P_g. Use the physical basic labels and
the designated coefficient subspace S=D_*W', rather than inventing an
independent B'. -/
namespace RectangularH3.X2

open LinearMap
variable {k E V B : Type*} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  [FiniteDimensional k E] [FiniteDimensional k V] [FiniteDimensional k B]

theorem exceptional_actual_donor_0134
    (U : Submodule k B) (P : B →ₗ[k] V) (basic W S : Submodule k E)
    (hP : Function.Surjective (P.comp U.subtype))
    (hW : W ≤ basic) (hS : S ≤ basic) (hdis : Disjoint W S)
    (hDim : Module.finrank k (E ⧸ W) = Module.finrank k (B ⧸ U))
    (hsmall : Module.finrank k basic - Module.finrank k S ≤ Module.finrank k V)
    (hlarge : Module.finrank k V ≤ Module.finrank k E - Module.finrank k S) :
    ∃ J : E →ₗ[k] B, Function.Injective J ∧ Function.Surjective (P.comp J) ∧
      U ⊓ LinearMap.range J = W.map J ∧ S.map J ≤ LinearMap.ker P ∧
      LinearMap.ker ((P.comp J).comp basic.subtype) = S.comap basic.subtype ∧
      Module.finrank k ((basic.map J).map P) =
        Module.finrank k basic - Module.finrank k S := by
  obtain ⟨Y,hY,hYker,hRank⟩ := exceptional_basic_projection_0134 (V := V)
    basic S hS hsmall hlarge
  have hYS : S ≤ LinearMap.ker Y := by
    intro x hx
    have hs : (⟨x,hS hx⟩ : basic) ∈ S.comap basic.subtype := hx
    rw [← hYker] at hs
    exact hs
  have hYWi : Function.Injective (Y.comp W.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxb : (⟨(x:E),hW x.2⟩ : basic) ∈ LinearMap.ker (Y.comp basic.subtype) := hx
    rw [hYker] at hxb
    have hx0 : (x:E) ∈ (⊥ : Submodule k E) := hdis.le_bot ⟨x.2,hxb⟩
    apply Subtype.ext
    exact hx0
  obtain ⟨l,hl⟩ := (P.comp U.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hP)
  let L : W →ₗ[k] U := l.comp (Y.comp W.subtype)
  have hL : (P.comp U.subtype).comp L = Y.comp W.subtype := by
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hl (Y x)
  obtain ⟨J,hJi,hPJ,_,hJW,hJS⟩ :=
    exceptional_donor_frame_0134 U P Y W S L hP hL hYWi hDim hYS
  refine ⟨J,hJi,hPJ ▸ hY,hJW,hJS,?_,?_⟩
  · rw [hPJ,hYker]
  · rwa [← Submodule.map_comp J P basic,hPJ]

#print axioms exceptional_actual_donor_0134
end RectangularH3.X2
