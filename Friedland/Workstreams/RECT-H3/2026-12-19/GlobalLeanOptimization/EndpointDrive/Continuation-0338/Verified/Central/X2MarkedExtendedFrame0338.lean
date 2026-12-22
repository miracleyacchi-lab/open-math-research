import X2ExceptionalBasicImage1140
import X2ExceptionalOwnerExact1140
import Mathlib.LinearAlgebra.Isomorphisms
namespace RectangularH3.X2
open Submodule LinearMap Module
variable {k E H V A : Type*} [Field k] [Infinite k]
  [AddCommGroup E] [Module k E] [FiniteDimensional k E]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Finite A]

/-- Same exceptional secondary projection retains (77), maximal basic
image, and an arbitrary finite bank of enlarged physical stripe tests. -/
theorem x2_marked_extended_frame0338
    (Ui : Submodule k H) (P : H →ₗ[k] V)
    (W W₀ Wstar S B : Submodule k E) (m : ℕ)
    (tests : A → Submodule k E)
    (hP : Function.Surjective (P.comp Ui.subtype))
    (hDim : finrank k (E ⧸ W) ≤ finrank k (H ⧸ Ui))
    (hV : finrank k V = finrank k E - m) (hS : S ≤ Wstar) (hSB : S ≤ B)
    (hW : Disjoint S W) (h0 : Disjoint S W₀)
    (hWL : finrank k W+m ≤ finrank k E)
    (h0L : finrank k W₀+m ≤ finrank k E)
    (hstarL : finrank k Wstar+m ≤ finrank k E)
    (hm : finrank k S ≤ m)
    (hTests : ∀ i, finrank k (S ⊔ tests i : Submodule k E)+(m-finrank k S) ≤ finrank k E) :
    ∃ J : E →ₗ[k] H, Function.Injective J ∧
      Function.Surjective (P.comp J) ∧ finrank k (LinearMap.ker (P.comp J)) = m ∧
      LinearMap.ker (Ui.mkQ.comp J) = W ∧
      Disjoint (LinearMap.ker (P.comp J)) W ∧
      LinearMap.ker (P.comp J) ⊓ W₀ = ⊥ ∧
      LinearMap.ker (P.comp J) ⊓ Wstar = S ∧
      finrank k (B.map (P.comp J)) = min (finrank k V) (finrank k B - finrank k S) ∧
      ∀ i, LinearMap.ker (P.comp J) ⊓ tests i = S ⊓ tests i := by
  classical
  let Ts : Option Bool ⊕ A → Submodule k E := Sum.elim
    (fun o => match o with
      | none => W
      | some false => W₀
      | some true => Wstar) tests
  let _ : Nonempty (Option Bool ⊕ A) := ⟨.inl none⟩
  have hT : ∀ i, finrank k (S ⊔ Ts i : Submodule k E)+(m-finrank k S)≤finrank k E := by
    rintro (i|i)
    · rcases i with _|b
      · change finrank k (S⊔W : Submodule k E)+(m-finrank k S)≤finrank k E
        have := Submodule.finrank_add_le_finrank_add_finrank S W
        omega
      · cases b
        · change finrank k (S⊔W₀ : Submodule k E)+(m-finrank k S)≤finrank k E
          have := Submodule.finrank_add_le_finrank_add_finrank S W₀
          omega
        · change finrank k (S⊔Wstar : Submodule k E)+(m-finrank k S)≤finrank k E
          rw [sup_of_le_right hS]
          omega
    · exact hTests i
  obtain ⟨N,hSN,hr,hI,hB⟩ := x2_exceptional_basic_image1140 S B Ts (m-finrank k S) hT
  have hN : finrank k N=m := by omega
  have hq := N.finrank_quotient_add_finrank
  have h2 := (B.map N.mkQ).finrank_quotient_add_finrank
  have h3 := (N⊔B : Submodule k E).finrank_quotient_add_finrank
  rw [(Submodule.quotientQuotientEquivQuotientSup N B).finrank_eq] at h2
  rw [sup_of_le_right hSB] at hB
  have hBW : N⊓W=S⊓W := hI (.inl none)
  have hB₀ : N⊓W₀=S⊓W₀ := hI (.inl (some false))
  have hBs : N⊓Wstar=S⊓Wstar := hI (.inl (some true))
  have hdimS : finrank k S≤finrank k B := Submodule.finrank_mono hSB
  have hB' : finrank k (B.map N.mkQ)=min (finrank k V) (finrank k B-finrank k S) := by omega
  have hNW : Disjoint N W := disjoint_iff.mpr (hBW.trans hW.eq_bot)
  let e : (E⧸N) ≃ₗ[k] V := LinearEquiv.ofFinrankEq _ _ (by omega)
  let Y := e.toLinearMap.comp N.mkQ
  have hker : LinearMap.ker Y=N := by
    change LinearMap.ker (e.toLinearMap.comp N.mkQ)=N
    rw [LinearMap.ker_comp_of_ker_eq_bot _ e.ker,N.ker_mkQ]
  have hW' : ∀ x∈W,Y x=0 → x=0 := by
    intro x hx hy
    have hz : x∈LinearMap.ker Y := hy
    rw [hker] at hz
    exact Submodule.disjoint_def.mp hNW x hz hx
  obtain ⟨J,hJ,hY,hQ⟩ := x2_exceptional_owner_exact1140 Ui W P Y hP hDim hW'
  have hYS : Function.Surjective Y := e.surjective.comp N.mkQ_surjective
  refine ⟨J,hJ,hY.symm ▸ hYS,?_,hQ,?_,?_,?_,?_,?_⟩
  · rw [hY,hker,hN]
  · simpa [hY,hker] using hNW
  · simpa [hY,hker] using hB₀.trans h0.eq_bot
  · simpa [hY,hker] using hBs.trans (inf_of_le_left hS)
  · rw [hY]
    change finrank k (B.map (e.toLinearMap.comp N.mkQ))=_
    rw [Submodule.map_comp,LinearEquiv.finrank_map_eq]
    exact hB'
  · intro i
    rw [hY,hker]
    exact hI (.inr i)

#print axioms x2_marked_extended_frame0338
end RectangularH3.X2
