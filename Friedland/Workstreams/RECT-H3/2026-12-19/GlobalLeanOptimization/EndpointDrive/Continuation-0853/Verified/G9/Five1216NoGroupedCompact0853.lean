import FiveGapFourGroupedMass0711
import FiveGapFourM6CompactMass0853
namespace RectangularH3.Backwards107
open EarlyTransport46
open scoped BigOperators

/-- With two unit-width sources, the total required weighted delivery is
larger than their total mass when m≥5, for every cyclic width profile.
This rules out only the grouped construction, not GridSpan. -/
theorem five_12_16_no_grouped_compact0853 :
    ¬activeGroupedHit0411 5 12 16 := by
  intro h
  change ActiveGroupedGate0411 5 12 16 (expected 5 12 16) at h
  rw [show expected 5 12 16=31 by decide +kernel] at h
  obtain ⟨M,n,d,A,h⟩ := h
  obtain ⟨hW,hSum,hD,hMass⟩ := five_gap_four_grouped_mass0711 (m:=6) (by decide) M d A h
  let N (g : Fin 5) : ℕ := ((12-M g)*(16-(M g+M ((finRotate 5).symm g))))-
      (31-M g-M ((finRotate 5).symm g))
  change (∑ g : Fin 5,N g)≤∑ i : Fin 5,(d i).val*M i at hMass
  simp only [Fin.sum_univ_succ] at hSum hMass
  change (d 0).val+((d 1).val+((d 2).val+((d 3).val+(d 4).val)))=2 at hSum
  change N 0+(N 1+(N 2+(N 3+N 4)))≤
    (d 0).val*M 0+((d 1).val*M 1+((d 2).val*M 2+((d 3).val*M 3+(d 4).val*M 4))) at hMass
  have hD0 : M 0+M 1=12+(d 0).val := by
    have hh := hD (0:Fin 5)
    rwa [show finRotate 5 (0:Fin 5)=1 by decide] at hh
  have hW0 := hW (0:Fin 5)
  have hD1 : M 1+M 2=12+(d 1).val := by
    have hh := hD (1:Fin 5)
    rwa [show finRotate 5 (1:Fin 5)=2 by decide] at hh
  have hW1 := hW (1:Fin 5)
  have hD2 : M 2+M 3=12+(d 2).val := by
    have hh := hD (2:Fin 5)
    rwa [show finRotate 5 (2:Fin 5)=3 by decide] at hh
  have hW2 := hW (2:Fin 5)
  have hD3 : M 3+M 4=12+(d 3).val := by
    have hh := hD (3:Fin 5)
    rwa [show finRotate 5 (3:Fin 5)=4 by decide] at hh
  have hW3 := hW (3:Fin 5)
  have hD4 : M 4+M 0=12+(d 4).val := by
    have hh := hD (4:Fin 5)
    rwa [show finRotate 5 (4:Fin 5)=0 by decide] at hh
  have hW4 := hW (4:Fin 5)
  have hMass' : ((12-M 0)*(16-(M 0+M 4))-(31-M 0-M 4))+
      ((12-M 1)*(16-(M 1+M 0))-(31-M 1-M 0))+
      ((12-M 2)*(16-(M 2+M 1))-(31-M 2-M 1))+
      ((12-M 3)*(16-(M 3+M 2))-(31-M 3-M 2))+
      ((12-M 4)*(16-(M 4+M 3))-(31-M 4-M 3)) ≤
      (d 0).val*M 0+(d 1).val*M 1+(d 2).val*M 2+(d 3).val*M 3+(d 4).val*M 4 := by
    simpa only [N, show (finRotate 5).symm (0:Fin 5)=4 by decide,
      show (finRotate 5).symm (1:Fin 5)=0 by decide,show (finRotate 5).symm (2:Fin 5)=1 by decide,
      show (finRotate 5).symm (3:Fin 5)=2 by decide,show (finRotate 5).symm (4:Fin 5)=3 by decide,
      Nat.add_assoc] using hMass
  exact no_gap_four_mass_m6_compact0853 (M 0) (M 1) (M 2) (M 3) (M 4)
    (d 0).val (d 1).val (d 2).val (d 3).val (d 4).val hW0 hW1 hW2 hW3 hW4
    (by omega) hD0 hD1 hD2 hD3 hD4 hMass'

#print axioms five_12_16_no_grouped_compact0853
end RectangularH3.Backwards107
