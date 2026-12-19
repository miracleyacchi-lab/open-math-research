import ContactOpen
import CoreFanContactTensor286
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.MvPolynomial.Rename

/-! Common complement and actual tensor lower bound from exterior ranks. -/
namespace RectangularH3.FortyEight.SmallWide
open Module LinearMap RectangularH3.Contact
open scoped TensorProduct
variable {K Z S I O : Type*} [Field K] [Fintype I]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  [AddCommGroup S] [Module K S] [FiniteDimensional K S]

theorem fan_contact_common_complement292
    (f : I → Z) (U : O → Submodule K Z) (j₀ : O)
    (hdim : ∀ j, finrank K (Z ⧸ U j) = Fintype.card I)
    (hspan : ∀ j, Submodule.span K (Set.range ((U j).mkQ ∘ f)) = ⊤) :
    let L := Submodule.span K (Set.range f)
    LinearIndependent K f ∧ finrank K L = Fintype.card I ∧
      (∀ j, finrank K (Z ⧸ L) = finrank K (U j)) ∧
      (∀ j, Function.Surjective (L.mkQ.domRestrict (U j))) := by
  let L := Submodule.span K (Set.range f)
  have hb : LinearIndependent K ((U j₀).mkQ ∘ f) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hspan j₀]) (hdim j₀).symm
  have hf : LinearIndependent K f := hb.of_comp (U j₀).mkQ
  have hL : finrank K L = Fintype.card I := finrank_span_eq_card hf
  refine ⟨hf, hL, ?_, ?_⟩
  · intro j
    change finrank K (Z ⧸ L) = _
    have ha := L.finrank_quotient_add_finrank
    have hU := (U j).finrank_quotient_add_finrank
    rw [hL] at ha
    rw [hdim j] at hU
    omega
  · intro j q
    obtain ⟨z, rfl⟩ := L.mkQ_surjective q
    have hm : L.map (U j).mkQ = ⊤ := by
      dsimp only [L]
      rw [Submodule.map_span, ← Set.range_comp, hspan j]
    have hx : (U j).mkQ z ∈ L.map (U j).mkQ := by rw [hm]; exact Submodule.mem_top
    obtain ⟨l, hl, heq⟩ := hx
    have hu : z-l ∈ U j := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, heq, sub_self]
    have hl₀ : L.mkQ l = 0 := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact hl
    exact ⟨⟨z-l,hu⟩, by change L.mkQ (z-l) = L.mkQ z; rw [map_sub,hl₀,sub_zero]⟩

theorem fan_actual_contact_lower_of_common292
    (f : I → Z) (U : O → Submodule K Z) (j₀ : O)
    (hdim : ∀ j, finrank K (Z ⧸ U j) = Fintype.card I)
    (hspan : ∀ j, Submodule.span K (Set.range ((U j).mkQ ∘ f)) = ⊤)
    (J : I → Submodule K S) (Jo : O → Submodule K S)
    (hs : (⨆ j, Jo j) = ⊤)
    (h m : ℕ) (hm : ∀ i, finrank K (J i) = m)
    (hg : finrank K (U j₀) = h) (M : Submodule K (Z ⊗[K] S))
    (hsel : ∀ i (s : J i), f i ⊗ₜ[K] (s : S) ∈ M)
    (hout : ∀ j (z : U j) (s : Jo j), (z : Z) ⊗ₜ[K] (s : S) ∈ M) :
    h * finrank K S + Fintype.card I * m ≤ finrank K M := by
  classical
  let L := Submodule.span K (Set.range f)
  obtain ⟨hf, _, hd, hc⟩ := fan_contact_common_complement292 f U j₀ hdim hspan
  obtain ⟨coord, hcoord⟩ := fan_contact_tensor_coords286 hf
  have hz : ∀ i, L.mkQ (f i) = 0 := fun i =>
    by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact Submodule.subset_span ⟨i,rfl⟩
  have he := fan_contact_tensor_actual_lower286 M L.mkQ f coord hz hcoord J U Jo hsel hout hs hc
  have hd' : finrank K (Z ⧸ L) = h := (hd j₀).trans hg
  simpa only [hd', hm, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] using he

#print axioms fan_contact_common_complement292
#print axioms fan_actual_contact_lower_of_common292
end RectangularH3.FortyEight.SmallWide
