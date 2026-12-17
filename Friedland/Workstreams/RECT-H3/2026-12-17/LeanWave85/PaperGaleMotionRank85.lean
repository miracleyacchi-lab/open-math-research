import PaperGaleMaxLift85

/-! Exact rank of the supported projection for the genuine marked Gale
map. The supported-range premise is proved from maximality and the
initial kernel word, rather than supplied as an input. -/
namespace RectangularH3.Paper
open Matrix Module
variable {K I E H : Type} [Field K] [Infinite K]
    [Fintype I] [Fintype E] [Fintype H]
variable {J : I → Type} [∀ i, Fintype (J i)]

theorem maximal_gale_motion_rank85 (L : I → Submodule K (E → K))
    (b : ∀ i, Basis (J i) K (L i)) (G : Matrix H I K)
    (hmax : ∀ D : Matrix H I K, finrank K (LinearMap.range (galeLabels83 D L)) ≤
      finrank K (LinearMap.range (galeLabels83 G L)))
    (f : ∀ i, L i) (hf : galeLabels83 G L f=0) (P : Submodule K (E → K))
    (hF : ∀ i, (f i : E → K) ∈ P)
    (hspan : Submodule.span K (Set.range (fun i => (⟨f i,hF i⟩ : P))) = ⊤)
    (c w : ℕ) (hc : c ≤ Fintype.card I) (hw : w ≤ finrank K P)
    (hsize : Fintype.card H = Fintype.card I-c)
    (hinter : ∀ i, finrank K (L i ⊓ P : Submodule K (E → K)) = finrank K P-w) :
    finrank K (LinearMap.range ((quotientLabels83 P L).domRestrict
      (galeSupported83 G P L))) + c*finrank K P =
      finrank K (LinearMap.ker (galeLabels83 G L)) + Fintype.card I*w :=
  exact_gale_rank83 G P L c w hc hw hsize hinter
    (maximal_gale_supported_range85 L b G hmax f hf P hF hspan)

#print axioms maximal_gale_motion_rank85
end RectangularH3.Paper
