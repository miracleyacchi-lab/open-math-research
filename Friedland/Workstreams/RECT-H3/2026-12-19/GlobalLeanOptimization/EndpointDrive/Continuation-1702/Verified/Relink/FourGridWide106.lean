import FourOwnerComplement106
import FourBoundedPackets106
import ThirdFiveGridAssembly103
import ThirdCanonicalActualPacketWidth103

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

/-- Axis four, all large widths, using the exact complement width at every
receiver rather than a uniform minimum-width restriction. -/
theorem third_gap_four_wide106 {b : Nat} (hb : 25≤b) :
    GridSpan 4 b (4+b+1) (expected 4 b (4+b+1)) := by
  classical
  let c := 4+b+1
  let r := expected 4 b c
  let m := thirdFourM102 b
  let M := thirdFourOwner102 4 b
  let W (g : Fin 4) := c-(M g+M ((finRotate 4).symm g))
  let K (g : Fin 4) := b-M g
  let N (g : Fin 4) := r-M g-M ((finRotate 4).symm g)
  let X (g : Fin 4) : Int := ((K g*W g : Nat):Int)-(N g:Int)
  let D (i : Fin 4) := M i+M (finRotate 4 i)-b
  let ρ := thirdRotate102 4
  have hfour : thirdCritical101 4 b=thirdFourRank101 4 b :=
    (third_four_direct_iff106 b).2 (by omega)
  obtain ⟨hT,hM,hW,hD⟩ := third_four_natural_owners102 (by decide : 4≤4)
    (by omega : 17≤b) hfour
  have hTR : (∑ g,M g)=r := hT
  have hTR' : (∑ g,M g)=2*b+3 := by
    rw [hTR]
    change thirdCritical101 4 b=2*b+3
    rw [hfour]
    change (4*(2*b+3)+4-1)/4=2*b+3
    omega
  have hm : 13≤m := by dsimp [m,thirdFourM102]; omega
  let d (i : Fin 4) : Fin 2 := ⟨D i-1, by have h := (hD i).2.1; change D i≤2 at h; omega⟩
  let w (j : Fin 2) := j.val+1
  let Q := thirdShiftQuota102 ρ M d
  have hd (i : Fin 4) : w (d i)=D i := by
    have h := (hD i).1
    change 1≤D i at h
    change D i-1+1=D i
    omega
  have hw (j : Fin 2) : w j=1 ∨ w j=2 := by
    have h := j.isLt
    change j.val+1=1 ∨ j.val+1=2
    omega
  have hWidth (i : Fin 4) : W (ρ i)=w (d i)+2 := by
    rw [hd]
    exact four_receiver_width106 M hTR' i
      (by have hh := (hD i).1; change 1≤D i at hh; dsimp [D] at hh; omega)
  have hWidthAt (g : Fin 4) : W g=w (d (ρ.symm g))+2 := by
    simpa only [ρ.apply_symm_apply] using hWidth (ρ.symm g)
  have hP (j : Fin 2) : w j+1=2 ∨ w j+1=3 := by rcases hw j with h|h <;> omega
  have hMin (i : Fin 4) : 6≤M i := by have h : m≤M i := (hM i).1; omega
  let ok (i g : Fin 4) := i≠g ∧ finRotate 4 i≠g
  let legal : ∀ i, ok i (ρ i) := third_rotate_legal102 (by decide : 4≤4)
  let pp := thirdShortShiftPlan103 ρ M d (fun j => w j+1) ok legal hP hMin
  let plan := fun j => (pp j).val
  let roster : (Σ g, Fin (M g)) ≃ Fin r :=
    (Fintype.equivFin _).trans <| finCongr <| by
      simpa only [Fintype.card_sigma,Fintype.card_fin] using hTR
  have hct (g : Fin 4) : M g+M ((finRotate 4).symm g)<c := by
    have hh : 3≤W g := (hW g).1
    dsimp [W] at hh
    omega
  apply grid_of_actual_width_canonical_plan103 (by decide : 3≤4) M roster d Q w plan
    (fun g => (hM g).2.2) hct (fun g => (hW g).2.2)
  · intro i
    rw [hd]
    exact (hD i).2.2.1
  · intro g j p he
    obtain ⟨hClass,hSz⟩ := third_short_shift_packet_fit106 ρ M d (fun j => w j+1) ok legal hP hMin j p
    change d (ρ.symm ((plan j).dst p))=j at hClass
    change (plan j).sz p≤w j+1+1 at hSz
    rw [he] at hClass
    change (plan j).sz p≤W g
    rw [hWidthAt,hClass]
    simpa only [Nat.add_assoc] using hSz
  · intro g
    have he : 0<W g := by have h : 3≤W g := (hW g).1; omega
    change (∑ j, (w j+1)*((thirdShiftQuota102 ρ M d j g+W g-1)/W g)) ≤K g
    rw [third_shift_weighted_slot102 ρ M d w g he]
    have hmg : M (ρ.symm g)≤m+1 := (hM (ρ.symm g)).2.1
    have hkg : m-2≤K g := (hW g).2.1
    rw [hWidthAt]
    rcases hw (d (ρ.symm g)) with h|h
    · rw [h]
      omega
    · have hW4 : W g=4 := by rw [hWidthAt,h]
      have hMg : m≤M g ∧ M g≤m+1 := ⟨(hM g).1,(hM g).2.1⟩
      have hMp : m≤M ((finRotate 4).symm g) := (hM _).1
      have hpar : b=2*m ∨ b+1=2*m := by dsimp [m,thirdFourM102]; omega
      have hK' : m-1≤K g := by
        change 4+b+1-(M g+M ((finRotate 4).symm g))=4 at hW4
        change m-1≤b-M g
        rcases hpar with hpar|hpar <;> omega
      rw [h]
      omega
  · intro g
    change (((K g*W g : Nat):Int)-(((∑ k,M k)-M g-M ((finRotate 4).symm g):Nat):Int))
      ≤ ((∑ j, w j*thirdShiftQuota102 ρ M d j g : Nat):Int)
    rw [hTR,third_shift_weighted_delivery102,hd]
    have hx := (hD (ρ.symm g)).2.2.2
    change X (ρ (ρ.symm g)) ≤ ((M (ρ.symm g)*D (ρ.symm g) : Nat):Int) at hx
    rw [ρ.apply_symm_apply,Nat.mul_comm] at hx
    exact hx

#print axioms third_gap_four_wide106
end RectangularH3.EarlyTransport46

