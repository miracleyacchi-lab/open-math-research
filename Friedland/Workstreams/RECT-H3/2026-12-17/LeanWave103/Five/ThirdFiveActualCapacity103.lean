import ThirdFourNaturalOwners102
import ThirdShortShiftPlan103

namespace RectangularH3.EarlyTransport46
open scoped BigOperators Nat

private theorem third_four_five_width103 {b : Nat}
    (hr : thirdLiteralExpected101 5 b (5+b+1) = (5*(2*b+3)) ⌈/⌉ 4) :
    (b%2=0 ∧ 20≤b) ∨ (b%2=1 ∧ 65≤b) := by
  have ht := (third_four_trigger_iff102 (a:=5) (b:=b) (by decide)).mp hr
  have hceil : (5*(2*b+3)) ⌈/⌉ 4 = (5*(2*b+3)+4-1)/4 := rfl
  rw [hceil] at ht
  by_cases hp : b%2=0
  · left
    have hs : 5*(2*b+3)+4-4*((5*(2*b+3)+4-1)/4)=3 := by omega
    rw [hs] at ht
    exact ⟨hp, by omega⟩
  · right
    have hs : 5*(2*b+3)+4-4*((5*(2*b+3)+4-1)/4)=1 := by omega
    rw [hs] at ht
    exact ⟨by omega, by omega⟩



theorem third_four_five_small_parity103 {b : Nat}
    (hfour : thirdCritical101 5 b=thirdFourRank101 5 b) (hb : b≤28) :
    20≤b ∧ b%2=0 := by
  rcases third_four_five_width103 (b:=b) (by exact hfour) with h|h
  · exact ⟨h.2,h.1⟩
  · omega

/-- For the direct-four a=5 branch above the small checked interval, the
same shifted original labels fit in width four. The small terminal is
kept separate, since b=24 genuinely fails the plain shifted capacity. -/
theorem third_five_actual_capacity103 {b : Nat} (hb : 29≤b)
    (hfour : thirdCritical101 5 b = thirdFourRank101 5 b) :
    let M := thirdFourOwner102 5 b
    let R := thirdCritical101 5 b
    let W (g : Fin 5) := 5+b+1-(M g+M ((finRotate 5).symm g))
    let K (g : Fin 5) := b-M g
    let N (g : Fin 5) := R-M g-M ((finRotate 5).symm g)
    let X (g : Fin 5) : Int := ((K g*W g : Nat):Int)-(N g:Int)
    ∃ d : Fin 5 → Fin 2,
      let w (j : Fin 2) := j.val+1
      let Q := thirdShiftQuota102 (thirdRotate102 5) M d
      (∑ g, M g)=R ∧
      (∀ g, M g≤b ∧ 4≤W g ∧ b≤M g+M ((finRotate 5).symm g)) ∧
      (∀ i, b-M (finRotate 5 i)+w (d i)=M i) ∧
      (∀ g, (∑ j, (w j+1)*((Q j g+W g-1)/W g)) ≤K g) ∧
      (∀ g, X g ≤ ((∑ j, w j*Q j g : Nat):Int)) ∧
      ∃ plan : ∀ j, PhysicalPacketPlan96 (fun i : {i : Fin 5 // d i=j} => M i.val)
        (Q j) (w j+1) (fun i g => i.val≠g ∧ finRotate 5 i.val≠g),
      ∀ j (p : (plan j).Packet), (plan j).sz p≤4 := by
  intro M R W K N X
  obtain ⟨hT,hM,hW,hD⟩ := third_four_natural_owners102 (by decide : 4≤5)
    (by omega : 17≤b) hfour
  let m := thirdFourM102 b
  let D (i : Fin 5) := M i+M (finRotate 5 i)-b
  let ρ := thirdRotate102 5
  let d (i : Fin 5) : Fin 2 := ⟨D i-1, by have h := (hD i).2.1; change D i≤2 at h; omega⟩
  let w (j : Fin 2) := j.val+1
  let Q := thirdShiftQuota102 ρ M d
  have hd (i : Fin 5) : w (d i)=D i := by
    have h := (hD i).1
    change 1≤D i at h
    change D i-1+1=D i
    omega
  have hw (j : Fin 2) : w j≤2 := by
    have h := j.isLt
    change j.val+1≤2
    omega
  have hm : 9≤m := (third_four_word_parity102 (by decide : 4≤5) (by omega : 17≤b)).1
  have hmCases : (15≤m ∧ b=2*m) ∨ 20≤m := by
    have hp := third_four_five_width103 (b:=b) (by exact hfour)
    dsimp [m,thirdFourM102]
    omega
  let pp (j : Fin 2) := thirdShortShiftPlan103 ρ M d (fun j => w j+1)
      (fun i g => i≠g ∧ finRotate 5 i≠g)
      (third_rotate_legal102 (by decide : 4≤5))
      (fun j => by have hj := hw j; change j.val+1≤2 at hj; change j.val+1+1=2 ∨ j.val+1+1=3; omega)
      (fun i => by have hi : m≤M i := (hM i).1; omega) j
  refine ⟨d,hT,fun g => ⟨(hM g).2.2,(hW g).1,(hW g).2.2⟩,?_,?_,?_,fun j => (pp j).val,
    fun j => (pp j).property⟩
  · intro i
    change b-M (finRotate 5 i)+w (d i)=M i
    rw [hd]
    exact (hD i).2.2.1
  · intro g
    have he : 4≤W g := (hW g).1
    change (∑ j, (w j+1)*((thirdShiftQuota102 ρ M d j g+W g-1)/W g)) ≤K g
    rw [third_shift_weighted_slot102 ρ M d w g (by omega)]
    have hq := directFour_ceil_width102 (by decide : 0<4) he (hM (ρ.symm g)).2.1
    change (M (ρ.symm g)+W g-1)/W g≤(m+1+4-1)/4 at hq
    have hp := Nat.mul_le_mul (show w (d (ρ.symm g))+1≤3 by have hh := hw (d (ρ.symm g)); omega) hq
    have hk : m-2≤K g := (hW g).2.1
    rcases hmCases with ⟨hma,hmb⟩|hma
    · have hmg : M g≤m+1 := (hM g).2.1
      have hk' : m-1≤K g := by change m-1≤b-M g; omega
      exact hp.trans (show 3*((m+1+4-1)/4)≤K g by omega)
    · exact hp.trans (show 3*((m+1+4-1)/4)≤K g by omega)
  · intro g
    change X g ≤ ((∑ j, w j*thirdShiftQuota102 ρ M d j g : Nat):Int)
    rw [third_shift_weighted_delivery102,hd]
    have hx := (hD (ρ.symm g)).2.2.2
    change X (ρ (ρ.symm g)) ≤ ((M (ρ.symm g)*D (ρ.symm g) : Nat):Int) at hx
    rw [ρ.apply_symm_apply,Nat.mul_comm] at hx
    exact hx

#print axioms third_five_actual_capacity103
end RectangularH3.EarlyTransport46
