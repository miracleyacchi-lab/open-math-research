import Target
import ThirdFourActualCapacity103

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

/-- Exact interface of the checked canonical pure physical-plan theorem, at
the two derivative classes of direct-four.  Keeping this as a proposition
lets the arithmetic-to-grid join be replayed independently of rehydrating
the large geometric import graph. -/
abbrev ThirdCanonicalGeometry103 (a b c r : ℕ) : Prop :=
  ∀ (_ha : 3≤a) (M : Fin a → ℕ) (_roster : (Σ g, Fin (M g)) ≃ Fin r)
    (d : Fin a → Fin 2) (Q : Fin 2 → Fin a → ℕ) (w : Fin 2 → ℕ)
    (_plan : ∀ j, PhysicalPacketPlan96 (fun i : {i : Fin a // d i=j} => M i.val)
      (Q j) (w j+1) (fun i g => i.val≠g ∧ finRotate a i.val≠g))
    (_bm : ∀ g, M g≤b) (_ct : ∀ g, M g+M ((finRotate a).symm g)<c)
    (_full : ∀ g, b≤M g+M ((finRotate a).symm g))
    (_hClass : ∀ i, b-M (finRotate a i)+w (d i)=M i)
    (_hsize : ∀ g j, 2*w j+1≤c-(M g+M ((finRotate a).symm g)))
    (_hK : ∀ g, (∑ j, (w j+1)*
      ((Q j g+(c-(M g+M ((finRotate a).symm g)))-1)/(c-(M g+M ((finRotate a).symm g)))))≤b-M g)
    (_hX : ∀ g, (((b-M g)*(c-(M g+M ((finRotate a).symm g))) : ℕ) : ℤ) -
      (((∑ i, M i)-M g-M ((finRotate a).symm g) : ℕ) : ℤ)≤
        ∑ j, (w j*Q j g : ℕ)),
    GridSpan a b c r

private noncomputable def thirdFourRoster103 {a r : ℕ} (M : Fin a → ℕ)
    (hR : (∑ g,M g)=r) : (Σ g, Fin (M g)) ≃ Fin r :=
  (Fintype.equivFin _).trans <| finCongr <| by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using hR

/-- Certified argument flow from the literal direct-four critical rank to
the geometry theorem. No geometric or packet hypothesis is introduced beyond
that existing theorem itself. -/
theorem third_four_grid_assembly103 {a b : ℕ} (ha : 6≤a) (hb : 17≤b)
    (hfour : expected a b (a+b+1)=(a*(2*b+3)) ⌈/⌉ 4)
    (geometry : ThirdCanonicalGeometry103 a b (a+b+1) (expected a b (a+b+1))) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  classical
  let c := a+b+1
  let r := expected a b c
  let M := thirdFourOwner102 a b
  obtain ⟨d,hR,hM,hW,hClass,hsize,hK,hX,⟨plan⟩⟩ := third_four_actual_capacity103 ha hb hfour
  let Q := thirdShiftQuota102 (thirdRotate102 a) M d
  let w (j : Fin 2) := j.val+1
  have hR' : (∑ g,M g)=r := hR
  have hct (g : Fin a) : M g+M ((finRotate a).symm g)<c := by
    have hh := (hW g).1
    change a-1≤c-(M g+M ((finRotate a).symm g)) at hh
    omega
  apply geometry (by omega) M (thirdFourRoster103 M hR') d Q w plan
    (fun g => (hM g).2.2) hct (fun g => (hW g).2.2) hClass hsize hK
  intro g
  rw [hR']
  exact hX g

#print axioms third_four_grid_assembly103
end RectangularH3.EarlyTransport46
