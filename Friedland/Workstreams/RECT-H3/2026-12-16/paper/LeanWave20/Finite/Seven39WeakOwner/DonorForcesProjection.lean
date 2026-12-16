import GF3WideSplit

namespace RectangularH3.GF3Wide
open Matrix

theorem donor_forces_H_surjective {a b c r d e h : ℕ}
    (Z : Mat d c) (H : Fin c → Mat h e) (G : Fin r → Mat e (a+b))
    (tag : Fin c ⊕ Fin d ≃ Fin r)
    (hD : Function.Surjective (donor Z H G tag).mulVec) (k : Fin c) :
    Function.Surjective (H k).mulVec := by
  intro y
  let Y : Fin (c*h) → F := fun i => y (finProdFinEquiv.symm i).2
  obtain ⟨w, hw⟩ := hD Y
  refine ⟨∑ t : Fin d, Z t k •
      (G (tag (.inr t))).mulVec (fun l => w (finProdFinEquiv (t,l))), ?_⟩
  funext j
  calc
    _ = (donor Z H G tag).mulVec w (finProdFinEquiv (k,j)) := (donor_mulVec Z H G tag w k j).symm
    _ = y j := by rw [hw]; simp only [Y,Equiv.symm_apply_apply]

#print axioms donor_forces_H_surjective
end RectangularH3.GF3Wide
