import Seven39Prefix
import GF3WideTangent
import GF3Wide73940RadialProducts

namespace RectangularH3.Packed3Fast.Seven39
open GF3Wide
open Packed3Big.GF3Wide73940Radial (x y q sec inv radial_zero radial_section radial_full)

theorem rows_val {p : ℕ} (hp : p ≤ 10) (j : Fin (p*396)) :
    (rows hp j).val = j.val := by
  obtain ⟨⟨g,i⟩,rfl⟩ := (finProdFinEquiv : Fin p × Fin 396 ≃ _).surjective j
  simp only [rows, Equiv.symm_apply_apply]
  change i.val%99+99*(4*g.val+i.val/99) = i.val+396*g.val
  omega

theorem full_rows (A : Mat (40*99) (90*46))
    (hs : Function.Surjective (A.submatrix (rows (le_refl 10)) id).mulVec) :
    Function.Surjective A.mulVec := by
  have hr : rows (le_refl 10) = id := by
    funext j
    exact Fin.ext (rows_val _ j)
  rw [hr] at hs
  exact hs

theorem all_blocks (H : Fin 10 → Contacts) (hw : ∀ g, Checked g (H g)) :
    Function.Surjective (N (grouped H)).mulVec :=
  full_rows _ (prefix_fill (le_refl 10) H hw)

def Owner (H : Contacts) (k : Fin 40) : Prop :=
  ∃ (S : Mat 143 99) (B : Mat 145 143),
    H k * G (finSumFinEquiv (.inl k : Fin 40 ⊕ Fin 90)) = 0 ∧
    H k * S = 1 ∧
    flatCols (G (finSumFinEquiv (.inl k : Fin 40 ⊕ Fin 90))) S * B = 1

/-- No unattached abstract donor/radial hypothesis remains: only the concrete contact
    block and owner inverses on this fixed family. -/
theorem terminal (H : Fin 10 → Contacts) (hw : ∀ g, Checked g (H g))
    (ho : ∀ k, Owner (grouped H) k) : GridSpan 7 39 40 130 := by
  unfold Owner at ho
  choose s b hs using ho
  let cert : Data 7 39 40 130 90 143 99 := {
    tag := finSumFinEquiv
    X := Packed3Big.matrix x 130 7
    Y := Packed3Big.matrix y 130 39
    Z := Z
    Q := Packed3Big.matrix q 143 273
    S := Packed3Big.matrix sec 273 143
    B := Packed3Big.matrix inv 273 273
    G := G
    H := grouped H
    Sown := s
    Bown := b
    Donor := N (grouped H)
  }
  exact grid_of_factored3 cert
    ⟨fun _ => rfl, radial_zero, radial_section, radial_full, fun k => (hs k).1,
      fun k => (hs k).2.1, fun k => (hs k).2.2, rfl, all_blocks H hw⟩ (by decide)

#print axioms rows_val
#print axioms all_blocks
#print axioms terminal
end RectangularH3.Packed3Fast.Seven39
