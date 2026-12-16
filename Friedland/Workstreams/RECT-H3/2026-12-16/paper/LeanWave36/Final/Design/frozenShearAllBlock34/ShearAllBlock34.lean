import ShearPalette34
import ShearThreeEndpoint34

/-! A strict H3 family missing the complete directed selector, including
all rotations and its mixed-width paths.  This is not a refutation of
the underlying H3 assertion or of unrelated routes. -/
namespace RectangularH3.ShortPencil.Steiner.Directed
open PencilBudget31
namespace Width

def SomeAxis (a b c : ℕ) :=
  let r := expected a b c
  Paid a b c r ∨ Paid a c b r ∨ Paid b c a r

theorem previous {a b c : ℕ} (X : Strict a b c) (H : Certified33 a b c) :
    SomeAxis a b c := by
  obtain ⟨ha,hb,hc,_⟩ := X
  have a₀ : 0<a := by omega
  have b₀ : 0<b := by omega
  have c₀ : 0<c := by omega
  rcases H with H|h|h|h
  rotate_left
  · exact .inl (shear33 h)
  · exact .inr (.inl (shear33 h))
  · exact .inr (.inr (shear33 h))
  rcases H with H|h|h|h
  rotate_left
  · exact .inl (shear32 h)
  · exact .inr (.inl (shear32 h))
  · exact .inr (.inr (shear32 h))
  rcases H with (h|h|h)|h|h|h|h
  · exact .inl (combined c₀ h)
  · exact .inr (.inl (combined b₀ h))
  · exact .inr (.inr (combined a₀ h))
  · obtain ⟨_,_,_,_,_,A,B⟩ := long_iff31.mp h
    exact .inl (triple A B)
  · exact .inl (mix c₀ h)
  · exact .inr (.inl (mix b₀ h))
  exact .inr (.inr (mix a₀ h))

theorem axis_of_certified {a b c : ℕ} (X : Strict a b c) (H : CertifiedAll34 a b c) :
    SomeAxis a b c := by
  rcases (compact_gate34 X).mp H with H|⟨hc,H⟩
  · exact previous X H
  obtain ⟨_,_,_,_,_,_,A,B⟩ := (allquota34_iff rfl).mp ⟨X.first,X.ordered₁,hc,within_cap X,H⟩
  exact .inl (triple A B)

theorem sharp_failures {s a b c : ℕ} (t : ℕ)
    (hs : s=t+3) (ha : a=s+2) (hb : b=s*s*a) (hc : c=s*b) :
    Strict a b c ∧ L a b<c ∧ ¬SomeAxis a b c ∧ ¬CertifiedAll34 a b c := by
  let r := s*a*((t+1)*(t+1)+5*(t+1)+5)+1
  have hs' : s=t+1+2 := by omega
  obtain ⟨hA,hB,hC,U,V,eq,small,_⟩ := no_proper_axes (t+1) hs' ha hb hc (r:=r) rfl
  have H : Strict a b c := ⟨hA,hB,hC,U⟩
  have hr : expected a b c=r := by
    rw [Nat.mul_comm r] at eq
    have hD : 0<a+b+c-2 := by omega
    apply le_antisymm
    · exact (ceilDiv_le_iff_le_mul hD).mpr (by omega)
    have K : a*b*c≤(a+b+c-2)*expected a b c := (ceilDiv_le_iff_le_mul hD).mp le_rfl
    by_contra e
    have J := Nat.mul_le_mul_left (a+b+c-2) (show expected a b c+1≤r by omega)
    rw [Nat.mul_add,Nat.mul_one] at J
    omega
  obtain ⟨A,B,C⟩ := sharp_widths (t+1) hs' ha hb hc (r:=r) rfl 4
  have no : ¬SomeAxis a b c := by
    unfold SomeAxis
    dsimp only
    rw [hr]
    rintro (h|h|h)
    · have := C.mp h;omega
    · have := B.mp h;omega
    have := A.mp h;omega
  exact ⟨H,V,no,fun h => no (axis_of_certified H h)⟩

#print axioms axis_of_certified
#print axioms sharp_failures
end Width
end RectangularH3.ShortPencil.Steiner.Directed
