import PureCanonicalActive2253
import Plateau
import OuterShiftBudget2033
import Mathlib.Tactic.Ring

namespace RectangularH3
open scoped Nat

theorem expected_odd_four_short_axis2253 {m : ℕ} (hm : 4≤m) :
    expected 4 (2*m+1) (2*m+4)=4*m+3 := by
  unfold expected
  rw [show 4+(2*m+1)+(2*m+4)-2=4*m+7 by omega]
  apply (ceil_eq_iff (show 0<4*m+7 by omega) (show 0<4*m+3 by omega)).mpr
  rw [show 4*m+3-1=4*m+2 by omega]
  constructor <;> nlinarith only [hm]

namespace EarlyTransport46
open scoped BigOperators

private def odd4u2253 (i : Fin 4) : ℕ := if i.val=0 then 0 else 1
private def odd4d2253 (i : Fin 4) : Fin 2 := (#[0,1,1,0] : Array (Fin 2))[i.val]!

theorem grid_odd_four_short_axis2253 {m : ℕ} (hm : 4≤m) :
    GridSpan 4 (2*m+1) (2*m+4) (4*m+3) := by
  let u := odd4u2253
  let M (i : Fin 4) := m+u i
  let d := odd4d2253
  let w (j : Fin 2) := j.val
  let ρ := thirdRotate102 4
  let Q := thirdShiftQuota102 ρ M d
  have hU : ∀ i,u i≤1 := by decide +kernel
  have htotal : (∑ i,u i)=3 := by decide +kernel
  have hR : (∑ i,M i)=4*m+3 := by
    simp only [M,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,htotal]
    rfl
  have hW : ∀ i,(d i).val=u i+u (finRotate 4 i)-1 := by decide +kernel
  have hT : ∀ g,1 ≤ u g+u ((finRotate 4).symm g) := by decide +kernel
  have hpacket (i) : w (d i)+1≤M i := by
    have hi := (d i).isLt
    change (d i).val+1≤m+u i
    omega
  have htab : ∀ g : Fin 4,
    let i := ρ.symm g
    let U := u g
    let V := u ((finRotate 4).symm g)
    let D := (d i).val
    (U=1 ∧ V=0 ∧ D=1 ∧ u i=1) ∨
    (U=0 ∧ V=1 ∧ D=1 ∧ u i=1) ∨ (U=1 ∧ V=1 ∧ D=0 ∧ u i≤1) := by decide +kernel
  apply grid_of_canonical_pure_physical_plan_active2253 (by decide : 3≤4)
    M (roster_of_count102 M hR) d Q w
    (fun j => thirdCyclicShiftPlan102 (by decide : 4≤4) M d w hpacket j)
  · intro g
    have hg := hU g
    dsimp [M]
    omega
  · intro g
    have h1 := hU g
    have h2 := hU ((finRotate 4).symm g)
    dsimp [M]
    omega
  · intro g
    have hp := hT g
    dsimp [M]
    omega
  · intro i
    have hi := hW i
    have hu := hU (finRotate 4 i)
    have hs := hT (finRotate 4 i)
    rw [Equiv.symm_apply_apply] at hs
    change (2*m+1)-(m+u (finRotate 4 i))+(d i).val=m+u i
    omega
  · intro g j hj
    have hh : j=d (ρ.symm g) := by
      by_contra h
      change 0 < (if d (ρ.symm g)=j then M (ρ.symm g) else 0) at hj
      simp [Ne.symm h] at hj
    subst j
    have ht := htab g
    change 2*(d (ρ.symm g)).val+1 ≤
      2*m+4-((m+u g)+(m+u ((finRotate 4).symm g)))
    rcases ht with ⟨h1,h2,h3,_⟩ | ⟨h1,h2,h3,_⟩ | ⟨h1,h2,h3,_⟩ <;>
      rw [h1,h2,h3] <;> omega
  · intro g
    let i := ρ.symm g
    let t := 2*m+4-(M g+M ((finRotate 4).symm g))
    have ht : 0<t := by
      have := hU g
      have := hU ((finRotate 4).symm g)
      dsimp [t,M]
      omega
    change (∑ j,(w j+1)*((Q j g+t-1)/t)) ≤ 2*m+1-M g
    rw [third_shift_weighted_slot102 ρ M d w g ht]
    have hh := htab g
    change ((d i).val+1)*((m+u i+(2*m+4-((m+u g)+(m+u ((finRotate 4).symm g))))-1)/
       (2*m+4-((m+u g)+(m+u ((finRotate 4).symm g)))))≤2*m+1-(m+u g)
    rcases hh with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
    · change u g=1 at h1
      change u ((finRotate 4).symm g)=0 at h2
      change (d i).val=1 at h3
      change u i=1 at h4
      rw [h1,h2,h3,h4,show 2*m+4-((m+1)+(m+0))=3 by omega]
      omega
    · change u g=0 at h1
      change u ((finRotate 4).symm g)=1 at h2
      change (d i).val=1 at h3
      change u i=1 at h4
      rw [h1,h2,h3,h4,show 2*m+4-((m+0)+(m+1))=3 by omega]
      omega
    · change u g=1 at h1
      change u ((finRotate 4).symm g)=1 at h2
      change (d i).val=0 at h3
      change u i≤1 at h4
      rw [h1,h2,h3,show 2*m+4-((m+1)+(m+1))=2 by omega]
      omega
  · intro g
    rw [hR,third_shift_weighted_delivery102 ρ M d w]
    let i := ρ.symm g
    let U := u g
    let V := u ((finRotate 4).symm g)
    let D := (d i).val
    have hh := htab g
    change (U=1 ∧ V=0 ∧ D=1 ∧ u i=1) ∨
      (U=0 ∧ V=1 ∧ D=1 ∧ u i=1) ∨ (U=1 ∧ V=1 ∧ D=0 ∧ u i≤1) at hh
    change (((2*m+1-(m+U))*(2*m+4-((m+U)+(m+V))) : ℕ):ℤ) -
      (((4*m+3)-(m+U)-(m+V) : ℕ):ℤ) ≤ ((D*(m+u i):ℕ):ℤ)
    have hU' : U≤1 := hU g
    have hV' : V≤1 := hU ((finRotate 4).symm g)
    simp only [Nat.cast_mul, Nat.cast_sub (show m+U≤2*m+1 by omega),
      Nat.cast_sub (show (m+U)+(m+V)≤2*m+4 by omega),
      Nat.cast_sub (show m+V≤4*m+3-(m+U) by omega),
      Nat.cast_sub (show m+U≤4*m+3 by omega)]
    push_cast
    rcases hh with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
    · rw [h1,h2,h3,h4]
      push_cast
      ring_nf
      omega
    · rw [h1,h2,h3,h4]
      push_cast
      ring_nf
      omega
    · rw [h1,h2,h3]
      push_cast
      ring_nf
      omega

#print axioms RectangularH3.expected_odd_four_short_axis2253
#print axioms grid_odd_four_short_axis2253
end EarlyTransport46
end RectangularH3
