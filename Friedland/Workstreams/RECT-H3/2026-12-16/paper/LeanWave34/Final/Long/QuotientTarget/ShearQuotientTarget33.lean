import RankQuotient33
import LongGateOfficial32
import ShearSelector32

namespace RectangularH3.ShortPencil.Steiner.Directed

/-- Two scalar tests, rather than a search over q, describe the union of
the original capped selector and its divisible sheared extension. -/
theorem quotient_gate_iff33 {a b c : ℕ} (ha : 4≤a) (hab : a≤b)
    (hc : L a b<c) (hs : c<(a-1)*(b-1)) :
    let r := expected a b c
    (∃ q, 3≤q ∧ (q≤a ∨ q%3=0) ∧ 3*(a*b)≤3*r+q*L a b ∧ c*q≤3*r) ↔
    (3*(a*b)≤3*r+a*L a b ∧
      3*(a*b*c)+(3*r%c)*L a b≤3*(r*(c+L a b))) ∨
    (a<3*(r/c) ∧ a*b*c+(r%c)*L a b≤r*(c+L a b)) := by
  dsimp only
  have old := long_official_iff32 ha hab hc hs
  have new :=
    RectangularH3.RankQuotient33.shear_iff (a:=a) (N:=a*b)
      (r:=expected a b c) (L:=L a b) (by omega : 0<c)
  constructor
  · rintro ⟨q,hq,hshape,hcost,hm⟩
    by_cases h : q≤a
    · exact .inl (old.mp (long_iff31.mpr ⟨hab,hc,q,hq,h,hcost,hm⟩))
    · exact .inr (new.mp ⟨q,by omega,Nat.dvd_of_mod_eq_zero (hshape.resolve_left h),hcost,hm⟩)
  · rintro (h|h)
    · obtain ⟨_,_,q,hq,hqa,hcost,hm⟩ := long_iff31.mp (old.mpr h)
      exact ⟨q,hq,.inl hqa,hcost,hm⟩
    · obtain ⟨q,hq,hdiv,hcost,hm⟩ := new.mpr h
      exact ⟨q,by omega,.inr (Nat.mod_eq_zero_of_dvd hdiv),hcost,hm⟩

theorem quotient_span33 {a b c : ℕ} (ha : 4≤a) (hab : a≤b)
    (hc : L a b<c) (hs : c<(a-1)*(b-1))
    (h : let r := expected a b c
      (3*(a*b)≤3*r+a*L a b ∧
        3*(a*b*c)+(3*r%c)*L a b≤3*(r*(c+L a b))) ∨
      (a<3*(r/c) ∧ a*b*c+(r%c)*L a b≤r*(c+L a b))) :
    GridSpan a b c (expected a b c) := by
  obtain ⟨q,hq,hshape,hcost,hm⟩ := (quotient_gate_iff33 ha hab hc hs).mpr h
  exact (long_all32 ha hab hc rfl hq hshape hcost hm).2

#print axioms quotient_gate_iff33
#print axioms quotient_span33
end RectangularH3.ShortPencil.Steiner.Directed
