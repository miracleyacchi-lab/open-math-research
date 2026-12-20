import FiveCorePhysicalPairLabels

namespace RectangularH3.FiveCorePoles.Cotangent
open Matrix
variable {G L : Type*} [DecidableEq G] [DecidableEq L]
variable {a : ℕ} {n r h : G → ℕ}

/-- Lift a one-label diagonal or two-label offdiagonal actual receipt to
an arbitrary original roster. Outside the indicated pair the factors
may be zero, since this is a local witness for a principal open. -/
theorem physical_pair_packet_extend
    (ι : L → G) (hi : Function.Injective ι)
    (s t : L) (selected : Fin a → Prop)
    (e : ∀ g, Fin (r g) ⊕ Fin (h g) ≃ Fin a × Fin (n g))
    (xs : ∀ l, Fin (r (ι l)) → Fin a → ℂ)
    (ys : ∀ l, Fin (r (ι l)) → Fin (n (ι l)) → ℂ)
    (hp : Function.Injective
      (physicalPairMatrix (n := n ∘ ι) (r := r ∘ ι) (h := h ∘ ι)
        xs ys (fun l => physicalBlockChart (xs l) (ys l) (e (ι l)))
        selected s t).mulVec) :
    ∃ (x : ∀ g, Fin (r g) → Fin a → ℂ) (y : ∀ g, Fin (r g) → Fin (n g) → ℂ),
      Function.Injective (physicalPairMatrix x y
        (fun g => physicalBlockChart (x g) (y g) (e g)) selected (ι s) (ι t)).mulVec := by
  have hx (E : ι s=ι t) :
      (E ▸ xs s : Fin (r (ι t)) → Fin a → ℂ) = xs t := by
    have H := hi E
    subst t
    rfl
  have hy (E : ι s=ι t) :
      (E ▸ ys s : Fin (r (ι t)) → Fin (n (ι t)) → ℂ) = ys t := by
    have H := hi E
    subst t
    rfl
  obtain ⟨x,y,hxs,hys,hxt,hyt⟩ := extend_physical_pair_values (ι s) (ι t)
    (xs s) (ys s) (xs t) (ys t) hx hy
  let F := fun g => physicalBlockChart (x g) (y g) (e g)
  have hF : F (ι t) = physicalBlockChart (xs t) (ys t) (e (ι t)) := by
    dsimp only [F]
    rw [hxt,hyt]
  refine ⟨x,y,?_⟩
  change Function.Injective (physicalPairMatrix x y F selected (ι s) (ι t)).mulVec
  rw [physicalPair_restrict_labels ι hi s t]
  have HH := physicalPair_locality (n := n ∘ ι) (r := r ∘ ι) (h := h ∘ ι)
    s t selected (fun l => x (ι l)) xs (fun l => y (ι l)) ys
    (fun l => F (ι l)) (fun l => physicalBlockChart (xs l) (ys l) (e (ι l))) hxs hys hF
  exact HH.symm ▸ hp

#print axioms physical_pair_packet_extend
end RectangularH3.FiveCorePoles.Cotangent
