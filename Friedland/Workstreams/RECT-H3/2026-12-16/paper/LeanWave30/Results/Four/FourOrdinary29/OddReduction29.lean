import OddParams29
import OddBoth29
import AllEven28
import MixedFirstGap

/-! All strict four-row targets outside the paired deficit.
The equivalence is a residual theorem, not an assertion of its RHS. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym
variable {b c : ℕ}

theorem odd_gate {m : ℕ} (hs : Strict 4 b c) (hc : b+4≤c)
    (he : expected 4 b c=2*m+1) (budget : (2*b-(m+1))*(c-(m+1))≤(m-b+2)*m) :
    GridSpan 4 b c (expected 4 b c) := by
  obtain ⟨D,k,l,hb,hm,hC,hd,hk,hl,hl'⟩ := odd_parameters hs hc he
  rw [show 2*b-(m+1)=k by omega, show c-(m+1)=l by omega, show m-b=D by omega] at budget
  rw [he]
  exact ordinary hb hm hC hd hk hl hl' budget (second hb hm hk budget)

theorem outside_paired (hs : Strict 4 b c) (hp : ¬ Paired b c) :
    GridSpan 4 b c (expected 4 b c) := by
  by_cases hx : c≤L 4 b
  · exact G59.short_four hs hx
  have hb := hs.ordered₁
  unfold L at hx
  by_cases h₃ : c=b+3
  · rw [h₃]
    exact OneSided.a4_first_gap b hb
  by_cases he : expected 4 b c % 2=0
  · exact even_all hs he
  let m := expected 4 b c/2
  have hr : expected 4 b c=2*m+1 := by unfold m;omega
  obtain ⟨D,k,l,hB,hm,hC,hd,hk,hl,hl'⟩ := odd_parameters hs (by omega) hr
  have h : k*l≤(D+2)*m := le_of_not_gt fun hg =>
    hp (paired_of_gap hB hm hC hr hk hl' hg)
  rw [hr]
  exact ordinary hB hm hC hd hk hl hl' h (second hB hm hk h)

theorem four_iff_paired :
    (∀ b c : ℕ, Strict 4 b c → GridSpan 4 b c (expected 4 b c)) ↔
    (∀ b c : ℕ, Strict 4 b c → Paired b c → GridSpan 4 b c (expected 4 b c)) := by
  refine ⟨fun h b c hs _ => h b c hs,fun h b c hs => ?_⟩
  by_cases hp : Paired b c
  · exact h b c hs hp
  exact outside_paired hs hp

#print axioms odd_gate
#print axioms outside_paired
#print axioms four_iff_paired
end RectangularH3.Four.Bins.Shape.Opposite.Asym
