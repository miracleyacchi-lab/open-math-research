import OfficialPureNumericRoster1858
import Band91AfterEvenPureQuota1858

namespace RectangularH3.Backwards107
open scoped BigOperators
open EarlyTransport46

private theorem band91_no_pure_numeric_roster1858 : ¬ pureNumericRosterHit1858 13 13 91 := by
  rintro ⟨p⟩
  have hR : (∑ i, p.M i) = 134 := p.hR.trans (by decide +kernel)
  have howner (i : Fin 13) : p.w (p.d i) ≤ 2 := by
    let j := p.d i
    let u : Fin (p.n j) := (p.cls j).symm ⟨i,rfl⟩
    have hu : (p.cls j u).val = i :=
      congrArg Subtype.val ((p.cls j).apply_symm_apply ⟨i,rfl⟩)
    have hx := p.hminS j u
    rw [hu] at hx
    have hn := p.hna j
    have hd : 0 < p.n j := by have := p.hn j; omega
    have hv : 1 ≤ (13+p.n j-1)/p.n j :=
      (Nat.le_div_iff_mul_le hd).2 (by omega)
    have hlow := Nat.mul_le_mul_right (2*(p.w j+1)-1)
      (by omega : 2 ≤ (13+p.n j-1)/p.n j+1)
    have hM := p.bm i
    change p.w j ≤ 2
    omega
  have hrow (i : Fin 13) : p.M i + p.M (finRotate 13 i) ≤ 15 := by
    have hf := p.full (finRotate 13 i)
    rw [(finRotate 13).symm_apply_apply] at hf
    have hw := p.weights i
    have hg := howner i
    omega
  have hn : (∑ i : Fin 13, p.M (finRotate 13 i)) = (∑ i : Fin 13, p.M i) :=
    Fintype.sum_equiv (finRotate 13) _ _ (fun _ => rfl)
  have hsum : (∑ i : Fin 13, (p.M i + p.M (finRotate 13 i))) ≤ ∑ _i : Fin 13, 15 :=
    Finset.sum_le_sum fun i _ => hrow i
  rw [Finset.sum_add_distrib,hn,hR] at hsum
  norm_num at hsum

theorem band91_live_after_pure_numeric_roster_1858 :
    Strict 13 13 91 ∧ scopeAfterPureNumericRoster1858 13 13 91 ∧
      Cap scopeAfterPureNumericRoster1858 13 13 91 := by
  obtain ⟨hs,hp,hcap⟩ := band91_live_after_even_pure_quota_1858
  exact ⟨hs,⟨hp,hcap,band91_no_pure_numeric_roster1858⟩,
    fun hu hnext => hcap hu hnext.1⟩

#print axioms band91_live_after_pure_numeric_roster_1858
end RectangularH3.Backwards107
