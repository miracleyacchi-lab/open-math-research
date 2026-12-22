import Target
import ThirdFiveActualCapacity103

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

/-- Only the actual packet at its destination must fit. This matches
`grid_of_actual_width_canonical_plan103` without any further inputs. -/
abbrev ThirdActualPacketGeometry103 (a b c r : Nat) : Prop :=
  ∀ (_ha : 3≤a) (M : Fin a → Nat) (_roster : (Σ g, Fin (M g)) ≃ Fin r)
    (d : Fin a → Fin 2) (Q : Fin 2 → Fin a → Nat) (w : Fin 2 → Nat)
    (plan : ∀ j, PhysicalPacketPlan96 (fun i : {i : Fin a // d i=j} => M i.val)
      (Q j) (w j+1) (fun i g => i.val≠g ∧ finRotate a i.val≠g))
    (_bm : ∀ g, M g≤b) (_ct : ∀ g, M g+M ((finRotate a).symm g)<c)
    (_full : ∀ g, b≤M g+M ((finRotate a).symm g))
    (_hClass : ∀ i, b-M (finRotate a i)+w (d i)=M i)
    (_hsize : ∀ g j (p : (plan j).Packet), (plan j).dst p=g →
      (plan j).sz p≤c-(M g+M ((finRotate a).symm g)))
    (_hK : ∀ g, (∑ j, (w j+1)*
      ((Q j g+(c-(M g+M ((finRotate a).symm g)))-1)/(c-(M g+M ((finRotate a).symm g)))))≤b-M g)
    (_hX : ∀ g, (((b-M g)*(c-(M g+M ((finRotate a).symm g))) : Nat) : Int) -
      (((∑ i, M i)-M g-M ((finRotate a).symm g) : Nat) : Int)≤
        ∑ j, (w j*Q j g : Nat)),
    GridSpan a b c r

theorem third_five_grid_assembly103 {b : Nat} (hb : 29≤b)
    (hfour : expected 5 b (5+b+1)=(5*(2*b+3)) ⌈/⌉ 4)
    (geometry : ThirdActualPacketGeometry103 5 b (5+b+1) (expected 5 b (5+b+1))) :
    GridSpan 5 b (5+b+1) (expected 5 b (5+b+1)) := by
  classical
  let c := 5+b+1
  let r := expected 5 b c
  let M := thirdFourOwner102 5 b
  obtain ⟨d,hR,hM,hClass,hK,hX,plan,hsize⟩ := third_five_actual_capacity103 hb hfour
  let Q := thirdShiftQuota102 (thirdRotate102 5) M d
  let w (j : Fin 2) := j.val+1
  have hR' : (∑ g,M g)=r := hR
  let roster : (Σ g, Fin (M g)) ≃ Fin r :=
    (Fintype.equivFin _).trans <| finCongr <| by
      simpa only [Fintype.card_sigma,Fintype.card_fin] using hR'
  have hct (g : Fin 5) : M g+M ((finRotate 5).symm g)<c := by
    have hh := (hM g).2.1
    change 4≤c-(M g+M ((finRotate 5).symm g)) at hh
    omega
  apply geometry (by decide) M roster d Q w plan (fun g => (hM g).1) hct
    (fun g => (hM g).2.2) hClass (fun g j p _ => (hsize j p).trans (hM g).2.1) hK
  intro g
  rw [hR']
  exact hX g

#print axioms third_five_grid_assembly103
end RectangularH3.EarlyTransport46
