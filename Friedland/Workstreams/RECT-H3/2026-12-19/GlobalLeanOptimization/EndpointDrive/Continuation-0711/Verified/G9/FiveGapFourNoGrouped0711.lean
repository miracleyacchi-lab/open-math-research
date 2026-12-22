import FiveGapFourGroupedMass0711
import FiveAllWidthSmallFixed0711
import FiveGapFourMassArithmetic0711
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- With two unit-width sources, the total required weighted delivery is
larger than their total mass when m≥5, for every cyclic width profile.
This rules out only the grouped construction, not GridSpan. -/
theorem no_grouped_even_gap_four0711 {m : ℕ} (hm : 5≤m) (hM : m≤7) :
    ¬activeGroupedHit0411 5 (2*m) (2*m+4) := by
  intro h
  change ActiveGroupedGate0411 5 (2*m) (2*m+4) (expected 5 (2*m) (2*m+4)) at h
  rw [show expected 5 (2*m) (2*m+4)=5*m+1 from expected_five_gap_four_even_short0711 (by omega) hM] at h
  obtain ⟨M,n,d,A,h⟩ := h
  obtain ⟨hW,hSum,hD,hMass⟩ := five_gap_four_grouped_mass0711 (by omega) M d A h
  let N (g : Fin 5) : ℕ := ((2*m-M g)*(2*m+4-(M g+M ((finRotate 5).symm g))))-
      (5*m+1-M g-M ((finRotate 5).symm g))
  change (∑ g : Fin 5,N g)≤∑ i : Fin 5,(d i).val*M i at hMass
  simp only [Fin.sum_univ_succ] at hSum hMass
  change (d 0).val+((d 1).val+((d 2).val+((d 3).val+(d 4).val)))=2 at hSum
  change N 0+(N 1+(N 2+(N 3+N 4)))≤
    (d 0).val*M 0+((d 1).val*M 1+((d 2).val*M 2+((d 3).val*M 3+(d 4).val*M 4))) at hMass
  have hD0 : M 0+M 1=2*m+(d 0).val := by
    have hh := hD (0:Fin 5)
    rwa [show finRotate 5 (0:Fin 5)=1 by decide] at hh
  have hW0 := hW (0:Fin 5)
  have hD1 : M 1+M 2=2*m+(d 1).val := by
    have hh := hD (1:Fin 5)
    rwa [show finRotate 5 (1:Fin 5)=2 by decide] at hh
  have hW1 := hW (1:Fin 5)
  have hD2 : M 2+M 3=2*m+(d 2).val := by
    have hh := hD (2:Fin 5)
    rwa [show finRotate 5 (2:Fin 5)=3 by decide] at hh
  have hW2 := hW (2:Fin 5)
  have hD3 : M 3+M 4=2*m+(d 3).val := by
    have hh := hD (3:Fin 5)
    rwa [show finRotate 5 (3:Fin 5)=4 by decide] at hh
  have hW3 := hW (3:Fin 5)
  have hD4 : M 4+M 0=2*m+(d 4).val := by
    have hh := hD (4:Fin 5)
    rwa [show finRotate 5 (4:Fin 5)=0 by decide] at hh
  have hW4 := hW (4:Fin 5)
  have hMass' : ((2*m-M 0)*(2*m+4-(M 0+M 4))-(5*m+1-M 0-M 4))+
      ((2*m-M 1)*(2*m+4-(M 1+M 0))-(5*m+1-M 1-M 0))+
      ((2*m-M 2)*(2*m+4-(M 2+M 1))-(5*m+1-M 2-M 1))+
      ((2*m-M 3)*(2*m+4-(M 3+M 2))-(5*m+1-M 3-M 2))+
      ((2*m-M 4)*(2*m+4-(M 4+M 3))-(5*m+1-M 4-M 3)) ≤
      (d 0).val*M 0+(d 1).val*M 1+(d 2).val*M 2+(d 3).val*M 3+(d 4).val*M 4 := by
    simpa only [N, show (finRotate 5).symm (0:Fin 5)=4 by decide,
      show (finRotate 5).symm (1:Fin 5)=0 by decide,show (finRotate 5).symm (2:Fin 5)=1 by decide,
      show (finRotate 5).symm (3:Fin 5)=2 by decide,show (finRotate 5).symm (4:Fin 5)=3 by decide,
      Nat.add_assoc] using hMass
  exact no_gap_four_mass_arithmetic0711 m (M 0) (M 1) (M 2) (M 3) (M 4)
    (d 0).val (d 1).val (d 2).val (d 3).val (d 4).val hm hW0 hW1 hW2 hW3 hW4
    (by omega) hD0 hD1 hD2 hD3 hD4 hMass'

#print axioms no_grouped_even_gap_four0711
end RectangularH3.Backwards107
