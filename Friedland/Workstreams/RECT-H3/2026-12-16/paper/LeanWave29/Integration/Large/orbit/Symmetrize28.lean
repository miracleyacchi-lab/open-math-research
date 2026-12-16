import StableOrbit28
import LiftsOpen28
import SymmetricExit28

/-! Permutation symmetry of the actual S, not of any selected frame,
    is enough. An orbit weight interpolates one good specialization and
    equivariantizes the tangent coefficients without losing the generic
    independence of lifts. -/
namespace RectangularH3.FortyEight
open Module MvPolynomial
noncomputable section
variable {a b r N p H ρ : ℕ} {I : Type*}

def StableSpace28 (out : Fin N ↪ Fin r)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ) : Prop :=
  ∀ g : outsideGroup28 out,
    Contact.Generic (fun z : Marks25 r a b → ℂ =>
      LinearMap.ker (sectionMap28 (z ∘ action28 out a b g) F) ≤
        LinearMap.ker (sectionMap28 z F))

theorem symmetrize_section28 (hr : r ≤ a*b) (out : Fin N ↪ Fin r)
    (t : Fin (H+ρ) → Fin r) (ht : ∀ l, t l ∉ Set.range out)
    (u : Fin (H+ρ) → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (v : Fin (H+ρ) → Fin b → MvPolynomial (Marks25 r a b) ℂ)
    (F : I → Fin b → Fin a → MvPolynomial (Marks25 r a b) ℂ)
    (hs : StableSpace28 out F)
    (hg : Contact.Generic (OriginalSection28 H ρ out t u v F)) :
    ∃ (U : Fin (H+ρ) → Fin a → MvPolynomial (Marks25 r a b) ℂ)
      (V : Fin (H+ρ) → Fin b → MvPolynomial (Marks25 r a b) ℂ),
      StableLifts28 out (fun l => liftSection28 (t l) (U l) (V l)) ∧
      Contact.Generic (OriginalSection28 H ρ out t U V F) := by
  classical
  obtain ⟨z,hz,hi⟩ := (hg.and (radial_independent28 hr)).nonempty
  obtain ⟨D,hD,h0⟩ := orbit_separate28 out z hi
  let U := fun l k => average28 out D (u l k)
  let V := fun l j => average28 out D (v l j)
  let Y := fun l => liftSection28 (t l) (U l) (V l)
  have hfix (f : MvPolynomial (Marks25 r a b) ℂ) :
      eval z (average28 out D f) = eval z f :=
    specialize_orbit28 (action28 out a b) rfl z D hD h0 f
  have hval (l) : sectionValue28 z (Y l) =
      sectionValue28 z (liftSection28 (t l) (u l) (v l)) := by
    funext j k
    simp only [sectionValue28,Y,U,V,liftSection28,map_add,map_mul,hfix]
  have hli := selected_open28 out Y z hi (by simp_rw [hval]; exact hz.2.2.2)
  have hrx := Contact.generic_forall (fun g : outsideGroup28 out =>
    (hs g).and (OneSided.generic_reindex (action28 out a b g) _ hg))
  refine ⟨U,V,average_stable28 out t ht D u v,?_⟩
  apply ((hg.and hrx).and hli).mono
  rintro x ⟨⟨hx,hxg⟩,hxli⟩
  refine ⟨hx.1,hx.2.1,?_,hxli⟩
  intro l
  change sectionValue28 x (liftSection28 (t l) (U l) (V l)) ∈ LinearMap.ker (sectionMap28 x F)
  unfold U V
  rw [average_lift28 out _ (ht l) D (u l) (v l) x]
  apply Submodule.sum_mem
  intro g _
  exact Submodule.smul_mem _ _ ((hxg g).1 ((hxg g).2.2.2.1 l))

#print axioms symmetrize_section28
end
end RectangularH3.FortyEight
