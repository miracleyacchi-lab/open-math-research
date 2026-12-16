import TrueEquations28
import AuxiliarySpace28

/-! Elimination in terms of the actual addition Jacobian. There is no
    auxiliary choice of a conormal, a moving space, a polynomial frame,
    a family of coefficients, or a choice of graph in the statement. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r N H ρ w n q₀ a₀ : ℕ} {scale Kmax : ℝ}

def trueContacts28 (a b c H ρ : ℕ) (out : Fin N ↪ Fin r)
    (t : Fin (H+ρ) → Fin r) (z : TripleMarks28 r a b c → ℂ) : Prop :=
  finrank ℂ (trueSpace28 z) = r + H ∧
    ∃ Y : Fin (H+ρ) → Fin b → Fin a → ℂ,
      (∀ l, Y l ∈ LinearMap.range (pairMap28 (z ∘ Sum.inl) (t l)) ⊓ trueSpace28 z) ∧
      LinearIndependent ℂ (fun l => (selectedRadials28 out (z ∘ Sum.inl)).mkQ (Y l))

def thirdAction28 (out : Fin N ↪ Fin r) (c : ℕ) (g : outsideGroup28 out) :
    Equiv.Perm (Fin r × Fin c) := Equiv.prodCongr g.val (Equiv.refl _)

theorem true_augmented28 (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r)
    (hg : Contact.Generic (trueContacts28 a b c H ρ out t)) :
    ∃ F : Fin b × Fin a → Fin b → Fin a → MvPolynomial (TripleMarks28 r a b c) ℂ,
      AugmentedStable28 out F (thirdAction28 out c) ∧
      Contact.Generic (AugmentedContacts28 H ρ out t F) := by
  obtain ⟨F,hF⟩ := true_equations28 r a b c
  refine ⟨F,?_,?_⟩
  · intro g
    apply (hF.and (OneSided.generic_reindex (moveTriples28 a b c g.val) _ hF)).mono
    intro z hz
    change LinearMap.ker (sectionMap28 (z ∘ moveTriples28 a b c g.val) F) ≤
      LinearMap.ker (sectionMap28 z F)
    rw [hz.1,hz.2]
    exact true_stable28 z g.val
  · apply (hg.and hF).mono
    intro z hz
    unfold AugmentedContacts28
    rw [hz.2]
    exact ⟨hz.1.1,true_radial28 z,hz.1.2⟩

theorem no_true_contacts28 (hs : Strict a b c) (hρ : 0 < ρ)
    (out : Fin N ↪ Fin (expected a b c)) (t : Fin (H+ρ) → Fin (expected a b c))
    (ht : ∀ l, t l ∉ Set.range out)
    (hw : ∀ l, a+b ≤ w + Fintype.card {j // t j = t l} + 2)
    (hq : q₀ ≤ deficit a b c / b) (ha : a₀ ≤ a)
    (hscale : 0 < scale) (hk : 0 ≤ Kmax) (hB : 0 < B (n+1) q₀ a₀)
    (hkq : ∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax)
    (htest : PointTest n b q₀ a₀ H N ρ scale Kmax ((H+ρ)*w : ℕ)) :
    ¬ Contact.Generic (trueContacts28 a b c H ρ out t) := by
  intro hg
  obtain ⟨F,hsym,ha'⟩ := true_augmented28 out t hg
  exact no_augmented28 hs hρ out t ht F (thirdAction28 out c) rfl (fun _ _ => rfl)
    hsym hw hq ha hscale hk hB hkq htest ha'

theorem true_witness28 (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r)
    (z : TripleMarks28 r a b c → ℂ)
    (hd : finrank ℂ (trueSpace28 z) = r+H)
    (u : Fin (H+ρ) → Vel28 r a b c → ℂ) (hu : ∀ l, u l ∈ jacKernel28 z)
    (hi : LinearIndependent ℂ (fun l =>
      (selectedRadials28 out (z ∘ Sum.inl)).mkQ (component28 z (t l) (u l)))) :
    trueContacts28 a b c H ρ out t z := by
  refine ⟨hd,fun l => component28 z (t l) (u l),?_,hi⟩
  intro l
  exact ⟨⟨(fun k => u l (t l,Sum.inl k),fun j => u l (t l,Sum.inr (Sum.inl j))),rfl⟩,
    true_component28 z (t l) _ (hu l)⟩

#print axioms true_augmented28
#print axioms no_true_contacts28
#print axioms true_witness28
end
end RectangularH3.FortyEight
