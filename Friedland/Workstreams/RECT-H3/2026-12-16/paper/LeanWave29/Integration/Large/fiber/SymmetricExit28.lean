import ActualSections28
import LiftSymmetry28
import TangentFibers28

/-! Intrinsic cost and spark are consequences of the displayed, genuine
    section data. Only span stability modulo selected radials is required;
    a moving frame need not be an equivariant list. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r H ρ w n q₀ a₀ N : ℕ} {I : Type*} {scale Kmax : ℝ}

/-- Original geometric section before any differentiation, coefficient
    choice, transport, projected rank equality, or tangent cost bound. -/
def OriginalSection28 (H ρ : ℕ) (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r)
    (u : Fin (H+ρ) → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (v : Fin (H+ρ) → Fin b → MvPolynomial (Marks25 r a b) ℂ)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (z : Marks25 r a b → ℂ) : Prop :=
  let S := LinearMap.ker (sectionMap28 z F)
  let Y := fun l => sectionValue28 z (liftSection28 (t l) (u l) (v l))
  finrank ℂ S = r+H ∧ (∀ i, Radial25 z i ∈ S) ∧ (∀ l, Y l ∈ S) ∧
  LinearIndependent ℂ (fun l => (selectedRadials28 out z).mkQ (Y l))

theorem section_ranks28 (hr : r ≤ a*b) (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r)
    (ht : ∀ l, t l ∉ Set.range out)
    (u : Fin (H+ρ) → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (v : Fin (H+ρ) → Fin b → MvPolynomial (Marks25 r a b) ℂ)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (hs : StableLifts28 out (fun l => liftSection28 (t l) (u l) (v l)))
    (hw : ∀ l, a+b ≤ w + Fintype.card {j // t j = t l} + 2)
    (hg : Contact.Generic (OriginalSection28 H ρ out t u v F)) :
    Contact.Generic (SectionRanks28 H ρ w out t u v F) := by
  apply ((hg.and (radial_independent28 hr)).and (lift_symmetry28 (ρ := ρ) out _ hs)).mono
  rintro z ⟨⟨⟨hd,hR,hX,hi⟩,hli⟩,hu⟩
  let S := LinearMap.ker (sectionMap28 z F)
  let Y := fun l => sectionValue28 z (liftSection28 (t l) (u l) (v l))
  have hY (l) : Y l ∈ LinearMap.range (pairMap28 z (t l)) ⊓ S := by
    refine ⟨⟨(fun k => eval z (u l k),fun j => eval z (v l j)),?_⟩,hX l⟩
    funext j k
    simp [Y,pairMap28,sectionValue28,liftSection28]
  refine ⟨hd,hi,?_,hu⟩
  intro l
  have hQ : Radial25 z (t l) ∈ selectedRadials28 out z :=
    Submodule.subset_span ⟨t l,ht l,rfl⟩
  have h := selected_cost28 z S _ t Y hi hY (t l) (hR _) hQ (hli.ne_zero _)
  have h' := hw l
  change finrank ℂ ((LinearMap.range (pairMap28 z (t l))).map S.mkQ) ≤ w
  omega

theorem no_original28 (hs : Strict a b c) (hρ : 0 < ρ)
    (out : Fin N ↪ Fin (expected a b c)) (t : Fin (H+ρ) → Fin (expected a b c))
    (ht : ∀ l, t l ∉ Set.range out)
    (u : Fin (H+ρ) → Fin a → MvPolynomial (Marks25 (expected a b c) a b) ℂ)
    (v : Fin (H+ρ) → Fin b → MvPolynomial (Marks25 (expected a b c) a b) ℂ)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 (expected a b c) a b) ℂ)
    (hst : StableLifts28 out (fun l => liftSection28 (t l) (u l) (v l)))
    (hw : ∀ l, a+b ≤ w + Fintype.card {j // t j = t l} + 2)
    (hq : q₀ ≤ deficit a b c / b) (ha : a₀ ≤ a)
    (hscale : 0 < scale) (hk : 0 ≤ Kmax) (hB : 0 < B (n+1) q₀ a₀)
    (hkq : ∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax)
    (htest : PointTest n b q₀ a₀ H N ρ scale Kmax ((H+ρ)*w : ℕ)) :
    ¬ Contact.Generic (OriginalSection28 H ρ out t u v F) := by
  intro hg
  have hR (i) : sectionEq28 F (radialSection28 a b i) := by
    apply section_generic28 _ _
    apply hg.mono
    intro z hz
    rw [radial_value28]
    exact hz.2.1 i
  have hX (l) : sectionEq28 F (liftSection28 (t l) (u l) (v l)) :=
    section_generic28 _ _ (hg.mono (fun _ h => h.2.2.1 l))
  exact no_sections28 hs hρ out t ht u v F hR hX hq ha hscale hk hB hkq htest
    (section_ranks28 (expected_pos_lt_product hs).2.le out t ht u v F hst hw hg)

#print axioms section_ranks28
#print axioms no_original28
end
end RectangularH3.FortyEight
