import Symmetrize28
import PolynomialPair28

/-! A common symmetric moving space and pointwise existence of
    independent contacts suffice. The contacts need not be given as a
    continuous, rational, polynomial, or equivariant family. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r N H ρ w n q₀ a₀ : ℕ} {I : Type*} [Fintype I] {scale Kmax : ℝ}

def PointContacts28 (H ρ : ℕ) (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (z : Marks25 r a b → ℂ) : Prop :=
  let S := LinearMap.ker (sectionMap28 z F)
  finrank ℂ S = r+H ∧ (∀ i, Radial25 z i ∈ S) ∧
  ∃ Y : Fin (H+ρ) → Fin b → Fin a → ℂ,
    (∀ l, Y l ∈ LinearMap.range (pairMap28 z (t l)) ⊓ S) ∧
    LinearIndependent ℂ (fun l => (selectedRadials28 out z).mkQ (Y l))

theorem arbitrary_lifts28 (hr : r ≤ a*b) (out : Fin N ↪ Fin r)
    (t : Fin (H+ρ) → Fin r) (ht : ∀ l, t l ∉ Set.range out)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (hs : StableSpace28 out F)
    (hg : Contact.Generic (PointContacts28 H ρ out t F)) :
    ∃ (U : Fin (H+ρ) → Fin a → MvPolynomial (Marks25 r a b) ℂ)
      (V : Fin (H+ρ) → Fin b → MvPolynomial (Marks25 r a b) ℂ),
      StableLifts28 out (fun l => liftSection28 (t l) (U l) (V l)) ∧
      Contact.Generic (OriginalSection28 H ρ out t U V F) := by
  have hm := Contact.generic_forall (fun i => max_rank28 (pairEquation28 F i))
  obtain ⟨z,⟨⟨_,_,Y,hY,hi⟩,hrz⟩,hmz⟩ := ((hg.and (radial_independent28 hr)).and hm).nonempty
  choose u v hv he using fun l => through_contact28 F (t l) z (hmz (t l)) (Y l) (hY l)
  have hli := selected_open28 out (fun l => liftSection28 (t l) (u l) (v l)) z hrz
    (by simp_rw [hv]; exact hi)
  apply symmetrize_section28 hr out t ht u v F hs
  apply (hg.and hli).mono
  intro x hx
  exact ⟨hx.1.1,hx.1.2.1,fun l => section_mem28 x F _ (he l),hx.2⟩

theorem no_contacts28 (hs : Strict a b c) (hρ : 0 < ρ)
    (out : Fin N ↪ Fin (expected a b c)) (t : Fin (H+ρ) → Fin (expected a b c))
    (ht : ∀ l, t l ∉ Set.range out)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 (expected a b c) a b) ℂ)
    (hst : StableSpace28 out F)
    (hw : ∀ l, a+b ≤ w + Fintype.card {j // t j = t l} + 2)
    (hq : q₀ ≤ deficit a b c / b) (ha : a₀ ≤ a)
    (hscale : 0 < scale) (hk : 0 ≤ Kmax) (hB : 0 < B (n+1) q₀ a₀)
    (hkq : ∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax)
    (htest : PointTest n b q₀ a₀ H N ρ scale Kmax ((H+ρ)*w : ℕ)) :
    ¬ Contact.Generic (PointContacts28 H ρ out t F) := by
  intro hg
  obtain ⟨u,v,hst',hg'⟩ := arbitrary_lifts28 (expected_pos_lt_product hs).2.le out t ht F hst hg
  exact no_original28 hs hρ out t ht u v F hst' hw hq ha hscale hk hB hkq htest hg'

#print axioms arbitrary_lifts28
#print axioms no_contacts28
end
end RectangularH3.FortyEight
