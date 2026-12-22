import SixOneD1Balanced
import Mathlib.Data.Fintype.EquivFin

namespace RectangularH3.FirstAxes.SixOne

abbrev d1Group (p ell : ℕ) (g : Fin ell) :=
  {j : Fin p // j.val % ell = g.val}

/-- The value of the quotient within one residue class selects a distinct
slot, including for empty classes. -/
def d1GroupQuotient {p ell m : ℕ} (g : Fin ell) (h : p ≤ ell*m) :
    d1Group p ell g ↪ Fin m where
  toFun j := ⟨j.val.val / ell, (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (j.val.isLt.trans_le (by simpa [Nat.mul_comm] using h))⟩
  inj' := by
    intro i j hq
    apply Subtype.ext
    apply Fin.ext
    have hh : i.val.val / ell = j.val.val / ell := congrArg Fin.val hq
    calc
      i.val.val = i.val.val % ell + ell*(i.val.val/ell) := (Nat.mod_add_div ..).symm
      _ = j.val.val % ell + ell*(j.val.val/ell) := by rw [hh, i.property, j.property]
      _ = j.val.val := Nat.mod_add_div ..

/-- The residues yield a particular balanced partition of the actual p
labels. This theorem chooses disjoint interior/exterior labels within one
minor, not incompatible global specializations for distinct minors. -/
theorem d1Group_actual_choices {k p ell K : ℕ} (g : Fin ell)
    (hk : 9 ≤ k) (hp : 2 ≤ p) (hpK : p ≤ 2*k+2) (hK : k ≤ K) (hℓ : 6 ≤ ell) :
    Nonempty (d1Group p ell g ↪ {j : Fin p // j.val%ell ≠ g.val}) ∧
      2 * Fintype.card (d1Group p ell g) ≤ K := by
  have h₁ : p ≤ ell * (K/2) := calc
    p ≤ 2*k+2 := hpK
    _ ≤ 6*(k/2) := by omega
    _ ≤ ell*(K/2) := Nat.mul_le_mul hℓ (by omega)
  have h₂ : p ≤ ell * (p/2) := calc
    p ≤ 6*(p/2) := by omega
    _ ≤ ell*(p/2) := Nat.mul_le_mul_right _ hℓ
  have hcard₁ := Fintype.card_le_of_embedding (d1GroupQuotient g h₁)
  have hcard₂ := Fintype.card_le_of_embedding (d1GroupQuotient g h₂)
  simp only [Fintype.card_fin] at hcard₁ hcard₂
  constructor
  · apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_subtype_compl (fun j : Fin p => j.val%ell = g.val), Fintype.card_fin]
    change Fintype.card (d1Group p ell g) ≤ p - Fintype.card (d1Group p ell g)
    omega
  · omega

#print axioms d1GroupQuotient
#print axioms d1Group_actual_choices
end RectangularH3.FirstAxes.SixOne
