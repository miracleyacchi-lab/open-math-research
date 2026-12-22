import EarlyGroupedGate0411
import EarlyActiveGate0338

namespace RectangularH3.Backwards107
open scoped BigOperators Nat
open EarlyTransport46

/-- Single-packet active delivery is exactly a special grouped delivery
on the same labels and owner word. -/
theorem active_hit_implies_grouped_0534 {a b c : ℕ} :
    activePermutationHit0338 a b c → activeGroupedHit0411 a b c := by
  classical
  rintro ⟨M,ρ,hR,hleg,hpacket,hM,hct,hfull,hsize,hslot,hX⟩
  let w := activeWidth0338 M b
  let d (i : Fin a) : Fin (b+1) := ⟨w i,by
    have hp := hpacket i
    have hb := hM i
    change w i+1≤M i at hp
    omega⟩
  let A (i g : Fin a) : ℕ := if g=ρ i then M i else 0
  have hd (i : Fin a) : (d i).val=w i := rfl
  have hrow (i : Fin a) : (∑ g,A i g)=M i := by simp [A]
  have hq (j : Fin (b+1)) (g : Fin a) :
      groupedQuota0411 d A j g=if d (ρ.symm g)=j then M (ρ.symm g) else 0 := by
    unfold groupedQuota0411
    rw [Finset.sum_eq_single (ρ.symm g)]
    · simp [A]
    · intro i _ hi
      have hne : g≠ρ i := by
        intro hh
        apply hi
        rw [hh,Equiv.symm_apply_apply]
      simp [A,hne]
    · simp
  refine ⟨M,b+1,d,A,hR,hrow,?_,?_,hM,hct,hfull,?_,?_,?_,?_⟩
  · intro i g
    by_cases he : g=ρ i
    · right
      simpa [A,he,hd,w] using hpacket i
    · left
      simp [A,he]
  · intro i g hg
    by_cases he : g=ρ i
    · simpa [he] using hleg i
    · simp [A,he] at hg
  · intro i
    have hb := hM (finRotate a i)
    have hf := hfull (finRotate a i)
    rw [Equiv.symm_apply_apply] at hf
    simp only [hd,w,activeWidth0338]
    omega
  · intro g j hp
    rw [hq] at hp
    by_cases he : d (ρ.symm g)=j
    · rw [←he,hd]
      exact hsize g
    · simp [he] at hp
  · intro g
    dsimp only
    let t := c-(M g+M ((finRotate a).symm g))
    have ht : 0<t := by dsimp [t];have := hct g;omega
    change (∑ j : Fin (b+1),(j.val+1)*((groupedQuota0411 d A j g+t-1)/t))≤b-M g
    simp_rw [hq]
    rw [Finset.sum_eq_single (d (ρ.symm g))]
    · simp only [if_true,hd]
      exact hslot g
    · intro j _ hj
      simp [Ne.symm hj,ht]
    · simp
  · intro g
    dsimp only
    simp_rw [hq]
    rw [Finset.sum_eq_single (d (ρ.symm g))]
    · simp only [if_true,hd]
      exact hX g
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

#print axioms active_hit_implies_grouped_0534
end RectangularH3.Backwards107
