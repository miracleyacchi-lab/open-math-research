import ShearPriceBlock34
import ShearSharpAxis34
import ShearCompletePrice33

/-! Every entry of the old directed selector has the required
arithmetic quota.  The reverse implication is deliberately not used. -/
namespace RectangularH3.ShortPencil.Steiner.Directed
open PencilBudget31
namespace Width

def Paid (a b c r : ℕ) := Available (a*b) (L a b) c r 4

theorem triple {a b c r q : ℕ}
    (A : 3*(a*b)≤3*r+q*L a b) (B : c*q≤3*r) : Paid a b c r := by
  obtain ⟨P,h,H⟩ := quota_of_slope (by decide : 0<3) A B
  exact ⟨P,h,fun x hx => ⟨(H x hx).1,Nat.le_trans (H x hx).2 (by decide)⟩⟩

theorem two {a b c r p z u v : ℕ} (hc : 0<c)
    (F : 4*(a*b)≤4*r+z*L a b) (H : pairFourCheck a b c r p z u v) : Paid a b c r := by
  obtain ⟨_,_,co,he,hm⟩ := H
  exact mixed_available (by decide : 0<2) (by decide : 2≤4) (by decide : 0<4)
    (by decide) co F hc he hm

theorem three {a b c r q z u v : ℕ} (hc : 0<c)
    (F : 4*(a*b)≤4*r+z*L a b) (H : tripleFourCheck a b c r q z u v) : Paid a b c r := by
  obtain ⟨_,_,co,he,hm⟩ := H
  exact mixed_available (by decide : 0<3) (by decide : 3≤4) (by decide : 0<4)
    (by decide) co F hc he hm

theorem combined {a b c r : ℕ} (hc : 0<c)
    (H : Combined30 a b c r) : Paid a b c r := by
  rcases H with h|h
  · obtain ⟨_,_,_,_,_,hco,hm,_⟩ := gate_iff30.mp h
    exact triple hco hm
  unfold Mix30 at h
  dsimp only at h
  obtain ⟨_,_,_,_,F,h|h|h⟩ := h
  · exact two hc F h
  · exact three hc F h
  exact three hc F h

theorem compressed {a b c r z : ℕ} (hc : 0<c)
    (H : tryHead31 a b c r z) : Paid a b c r := by
  unfold tryHead31 at H
  dsimp only at H
  obtain ⟨_,_,_,F,h⟩ := H
  have A := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) F
  rcases h with h|h|h
  · exact two hc A h
  · exact three hc A h
  exact three hc A h

theorem mix {a b c r : ℕ} (hc : 0<c) (H : Mixed31 a b c r) : Paid a b c r :=
  Or.elim H (compressed hc) (compressed hc)

theorem shear32 {a b c r : ℕ} (H : Shear.Gate32 a b c r) : Paid a b c r := by
  obtain ⟨_,_,_,_,_,_,_,_,A,B⟩ := Shear.gate_iff32.mp H
  exact triple A B

theorem shear33 {a b c r : ℕ} (H : Shear.Gate33 a b c r) : Paid a b c r := by
  obtain ⟨_,_,_,_,_,_,_,A,B,_⟩ := Shear.gate_iff33.mp H
  exact triple A B

#print axioms combined
#print axioms mix
#print axioms shear32
#print axioms shear33
end Width
end RectangularH3.ShortPencil.Steiner.Directed
