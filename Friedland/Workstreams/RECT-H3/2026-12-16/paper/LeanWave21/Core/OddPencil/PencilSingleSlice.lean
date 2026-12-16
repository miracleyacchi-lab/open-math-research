import PencilHeteroLocal

namespace RectangularH3.ShortPencil.Hetero
open MvPolynomial
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {s r : ℕ}

omit [Fintype I] [Fintype J] in
theorem cell_smul (i : I) (j : J) {W : Type*} (v : W → ℂ) (x : ℂ) :
    cell i j (x • v) = x • cell i j v := by
  funext p
  simp only [cell,ten,Pi.smul_apply,smul_eq_mul]
  ring

theorem one_const (w : Unit → ℂ) : w = w () • (fun _ => 1) := by
  funext p
  cases p
  simp

/-- The marked first and second tangent arms fill a cross. Unmarked
products fill the precise exterior rectangle of one trailing axis. -/
theorem singleton
    (ha : s≤Fintype.card I) (hb : s≤Fintype.card J)
    (hspace : (Fintype.card I-s)*(Fintype.card J-s)≤r-s)
    (q : Fin s ↪ Fin r) :
    ∃ p : Var I J r → ℂ,
      Function.Surjective ((matrix (W:=Unit) q (fun _ _ => 1)).map (eval p)).mulVec := by
  classical
  obtain ⟨α⟩ : Nonempty (Fin s ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ha)
  obtain ⟨β⟩ : Nonempty (Fin s ↪ J) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hb)
  let A := ((Set.range α)ᶜ : Set I)
  let B := ((Set.range β)ᶜ : Set J)
  have H : Fintype.card (A × B) ≤ r-Fintype.card (Fin s) := by
    simpa only [A,B,Fintype.card_prod,Fintype.card_compl_set,Fintype.card_range,Fintype.card_fin]
      using hspace
  apply slice q (fun _ _ => 1) α β
    (F := A × B) (fun k => e k.1.val) (fun k => e k.2.val) H
  intro S armL armR _ ext i j w
  by_cases hi : i∈Set.range α
  · obtain ⟨k,rfl⟩ := hi
    rw [one_const w,cell_smul]
    exact S.smul_mem _ (armL k j)
  by_cases hj : j∈Set.range β
  · obtain ⟨k,rfl⟩ := hj
    rw [one_const w,cell_smul]
    exact S.smul_mem _ (armR i k)
  exact ext (⟨i,hi⟩,⟨j,hj⟩) w

#print axioms singleton
end
end RectangularH3.ShortPencil.Hetero
