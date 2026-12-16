import KneserSwaps
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A pair of independent pivot restrictions witnessed on overlapping
receivers can be realized on disjoint receivers. Exact finite statement,
with no assumed genericity of the subspaces themselves. -/
namespace RectangularH3.Gale

open Module
variable {R K V : Type*} [Fintype R] [DecidableEq R] [Field K] [AddCommGroup V]
  [Module K V] [FiniteDimensional K V]

theorem same_line_of_non_disjoint {U W : Submodule K V}
    (hU : finrank K U = 1) (hW : finrank K W = 1) (h : ¬ Disjoint U W) : U = W := by
  have hh : U ⊓ W ≠ ⊥ := fun he => h (disjoint_iff.mpr he)
  have hd : 1 ≤ finrank K ↑(U ⊓ W) := Submodule.one_le_finrank_iff.mpr hh
  have h₁ : U ⊓ W = U := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  have h₂ : U ⊓ W = W := Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  exact h₁.symm.trans h₂

theorem disjoint_receivers_two_lines {m : ℕ} (hR : 2*m+1 ≤ Fintype.card R)
    (L : Mset R m → Submodule K V) (hL : ∀ s, finrank K (L s) = 1)
    {s t : Mset R m} (hst : Disjoint (L s) (L t)) :
    ∃ p q : Mset R m, Disjoint p.val q.val ∧ Disjoint (L p) (L q) := by
  by_contra! h
  have hm (p q : Mset R m) (hpq : Disjoint p.val q.val) : L p = L q :=
    same_line_of_non_disjoint (hL p) (hL q) (h p q hpq)
  have he := disjoint_forces_constant hR L hm s t
  rw [← he,disjoint_self] at hst
  have hh := hL s
  rw [hst,finrank_bot] at hh
  omega

theorem pivot_line_dim {W S P : Submodule K V}
    (hspan : S ⊔ P = W) (hw : finrank K W = 2*m+1)
    (hs : finrank K S = 2*m) (hp : finrank K P = 2) :
    finrank K ↑(P ⊓ S) = 1 := by
  rw [inf_comm]
  have hh := Submodule.finrank_sup_add_finrank_inf_eq S P
  rw [hspan,hw,hs,hp] at hh
  omega

#print axioms disjoint_receivers_two_lines
#print axioms pivot_line_dim
end RectangularH3.Gale
