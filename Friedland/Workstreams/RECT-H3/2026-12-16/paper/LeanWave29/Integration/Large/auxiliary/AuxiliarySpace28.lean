import ArbitraryLifts28
import EquivariantGraph28

/-! Third factors and free auxiliary coordinates may be present throughout
    the original geometric construction. They are not frozen before the
    outsider symmetry argument. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b c r N H ρ w n q₀ a₀ : ℕ} {δ I : Type*} [Fintype I] {scale Kmax : ℝ}

def AugmentedContacts28 (H ρ : ℕ) (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b ⊕ δ) ℂ)
    (z : Marks25 r a b ⊕ δ → ℂ) : Prop :=
  let S := LinearMap.ker (sectionMap28 z F)
  let x := z ∘ Sum.inl
  finrank ℂ S = r+H ∧ (∀ i, Radial25 x i ∈ S) ∧
  ∃ Y : Fin (H+ρ) → Fin b → Fin a → ℂ,
    (∀ l, Y l ∈ LinearMap.range (pairMap28 x (t l)) ⊓ S) ∧
    LinearIndependent ℂ (fun l => (selectedRadials28 out x).mkQ (Y l))

def AugmentedStable28 (out : Fin N ↪ Fin r)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b ⊕ δ) ℂ)
    (θ : outsideGroup28 out → Equiv.Perm δ) : Prop :=
  ∀ g : outsideGroup28 out,
    Contact.Generic (fun z : Marks25 r a b ⊕ δ → ℂ =>
      LinearMap.ker (sectionMap28 (z ∘ Equiv.sumCongr (action28 out a b g) (θ g)) F) ≤
        LinearMap.ker (sectionMap28 z F))

omit [Fintype I] in
theorem graph_section28 {σ : Type*} (A : δ → MvPolynomial σ ℂ)
    (F : I → Fin b → Fin a → MvPolynomial (σ ⊕ δ) ℂ) (x : σ → ℂ) :
    sectionMap28 x (fun i j k => bind₁ (Sum.elim X A) (F i j k)) =
      sectionMap28 (graphValue28 A x) F := by
  ext v i
  simp [sectionMap28,evaluate_graph28]

omit [Fintype I] in
theorem reduce_auxiliary28 (hr : r ≤ a*b)
    (out : Fin N ↪ Fin r) (t : Fin (H+ρ) → Fin r)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b ⊕ δ) ℂ)
    (θ : outsideGroup28 out → Equiv.Perm δ)
    (h1 : θ 1 = 1) (hm : ∀ g h, θ (g*h) = θ g * θ h)
    (hs : AugmentedStable28 out F θ)
    (hg : Contact.Generic (AugmentedContacts28 H ρ out t F)) :
    ∃ F' : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ,
      StableSpace28 out F' ∧ Contact.Generic (PointContacts28 H ρ out t F') := by
  classical
  have hf : Contact.Generic (fun x : Marks25 r a b → ℂ =>
      ∀ g : outsideGroup28 out, g ≠ 1 → x ∘ action28 out a b g ≠ x) := by
    apply (radial_independent28 hr).mono
    intro z hi g h he
    apply h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply hi.injective
    change Radial25 (z ∘ action28 out a b g) i = Radial25 z i
    rw [he]
  have hall := hg.and (Contact.generic_forall hs)
  obtain ⟨A,hA,he⟩ := generic_graph28 (action28 out a b) θ rfl h1
    (fun _ _ => rfl) hm hf hall
  let F' := fun i j k => bind₁ (Sum.elim X A) (F i j k)
  refine ⟨F',?_,?_⟩
  · intro g
    apply hA.mono
    intro x hx
    unfold F'
    rw [graph_section28,graph_section28,he]
    exact hx.2 g
  · apply hA.mono
    intro x hx
    unfold PointContacts28 F'
    rw [graph_section28]
    exact hx.1

theorem no_augmented28 (hs : Strict a b c) (hρ : 0 < ρ)
    (out : Fin N ↪ Fin (expected a b c)) (t : Fin (H+ρ) → Fin (expected a b c))
    (ht : ∀ l, t l ∉ Set.range out)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 (expected a b c) a b ⊕ δ) ℂ)
    (θ : outsideGroup28 out → Equiv.Perm δ)
    (h1 : θ 1 = 1) (hm : ∀ g h, θ (g*h) = θ g * θ h)
    (hst : AugmentedStable28 out F θ)
    (hw : ∀ l, a+b ≤ w + Fintype.card {j // t j = t l} + 2)
    (hq : q₀ ≤ deficit a b c / b) (ha : a₀ ≤ a)
    (hscale : 0 < scale) (hk : 0 ≤ Kmax) (hB : 0 < B (n+1) q₀ a₀)
    (hkq : ∀ j : Fin b, (quota b (deficit a b c) j : ℝ) ≤ Kmax)
    (htest : PointTest n b q₀ a₀ H N ρ scale Kmax ((H+ρ)*w : ℕ)) :
    ¬ Contact.Generic (AugmentedContacts28 H ρ out t F) := by
  intro hg
  obtain ⟨F',hF',hg'⟩ := reduce_auxiliary28 (expected_pos_lt_product hs).2.le out t F θ h1 hm hst hg
  exact no_contacts28 hs hρ out t ht F' hF' hw hq ha hscale hk hB hkq htest hg'

#print axioms graph_section28
#print axioms reduce_auxiliary28
#print axioms no_augmented28
end
end RectangularH3.FortyEight
