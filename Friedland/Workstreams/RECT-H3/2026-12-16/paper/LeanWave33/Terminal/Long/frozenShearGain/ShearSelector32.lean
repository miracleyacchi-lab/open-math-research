import ShearGate32
import ShearBound32

namespace RectangularH3.ShortPencil.Steiner.Directed

def Certified32 (a b c : ℕ) : Prop :=
  let r := expected a b c
  Certified31 a b c ∨ Shear.Gate32 a b c r ∨ Shear.Gate32 a c b r ∨ Shear.Gate32 b c a r

instance (a b c : ℕ) : Decidable (Certified32 a b c) := by unfold Certified32;infer_instance

theorem certified_grid32 {a b c : ℕ} (h : Certified32 a b c) :
    GridSpan a b c (expected a b c) := by
  rcases h with h|h|h|h
  · exact certified_grid31 h
  · exact Shear.gate_grid32 h
  · exact Boundary.Matching.swap_last (Shear.gate_grid32 h)
  · exact Boundary.Matching.swap_first (Boundary.Matching.swap_last (Shear.gate_grid32 h))

theorem certified32_of_certified31 {a b c : ℕ} (h : Certified31 a b c) : Certified32 a b c :=
  .inl h

theorem long_all32 {a b c r q : ℕ} (ha : 4≤a) (hab : a≤b) (hc : L a b<c)
    (hr : r=expected a b c) (hq : 3≤q) (hshape : q≤a ∨ q%3=0)
    (hcost : 3*(a*b)≤3*r+q*L a b) (hm : c*q≤3*r) :
    Certified32 a b c ∧ GridSpan a b c (expected a b c) := by
  subst r
  have H : Certified32 a b c := by
    by_cases h : q≤a
    · exact .inl (.inr (.inl (long_iff31.mpr ⟨hab,hc,q,hq,h,hcost,hm⟩)))
    obtain ⟨hb,hmax,hs⟩ := Shear.long_limits ha hab hc rfl hm
    exact .inr (.inl (Shear.gate_iff32.mpr ⟨hab,by unfold L at hc;omega,q,by omega,hb,
      hmax.le,hs,hshape.resolve_left h,hcost,hm⟩))
  exact ⟨H,certified_grid32 H⟩

theorem aligned32 {a b c q : ℕ} (ha : 4≤a) (hab : a≤b) (hc : L a b<c)
    (hq : 3≤q) (hshape : q≤a ∨ q%3=0)
    (he : 3*(a*b)=q*(L a b+c)) :
    Certified32 a b c ∧ GridSpan a b c (expected a b c) := by
  have hm := (expected_between_thirds (by omega : 2<a+b) he).1
  have hcost : 3*(a*b)≤3*expected a b c+q*L a b := by
    rw [Nat.mul_add,Nat.mul_comm q c] at he
    omega
  exact long_all32 ha hab hc rfl hq hshape hcost hm

#print axioms certified_grid32
#print axioms long_all32
#print axioms aligned32
end RectangularH3.ShortPencil.Steiner.Directed
