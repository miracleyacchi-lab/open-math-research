import SteinerDesignLaw24
import SteinerFanoPowers23

namespace RectangularH3.ShortPencil.Steiner

noncomputable section

/-- Products of two verified Steiner laws, with no group or field
assumption needed for the underlying points. -/
def SteinerLaw.prod {A B : Type*} (X : SteinerLaw A) (Y : SteinerLaw B) : SteinerLaw (A × B) where
  op u v := (X.op u.1 v.1,Y.op u.2 v.2)
  idem _u := Prod.ext (X.idem _) (Y.idem _)
  comm _u _v := Prod.ext (X.comm _ _) (Y.comm _ _)
  inv _u _v := Prod.ext (X.inv _ _) (Y.inv _ _)

def productDesign {a b m n : ℕ} (D : Design a m) (E : Design b n)
    (ha : ∀ i, (D.line i).card=3) (hb : ∀ j, (E.line j).card=3) :
    Σ r, Design (a*b) r := by
  let Q := (lawOfDesign D ha).prod (lawOfDesign E hb)
  let F : (Fin a × Fin b) ≃ Fin (a*b) := Fintype.equivFinOfCardEq (by simp)
  exact ⟨_,designOfLaw (a*b) (Q.reindex F)⟩

def mixedHead (i j : ℕ) := 7^i*13^j

def mixedS (i j : ℕ) := mixedHead i j / 3

theorem mixed_mod (i j : ℕ) : mixedHead i j % 3=1 := by
  have H (u n : ℕ) (h : u%3=1) : u^n%3=1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Nat.mul_mod,ih,h]
  unfold mixedHead
  rw [Nat.mul_mod,H 7 i (by decide),H 13 j (by decide)]

theorem mixed_order (i j : ℕ) : 3*mixedS i j+1=mixedHead i j := by
  have h := mixed_mod i j
  unfold mixedS
  omega

theorem mixed_pos {i j : ℕ} (h : 0 < i + j) : 0 < mixedS i j := by
  have hp (b n : ℕ) (hb : 0 < b) : 1 ≤ b^n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos hb))
  have H : 7 ≤ mixedHead i j := by
    unfold mixedHead
    by_cases hi : 0 < i
    · calc
        7=7^1 := rfl
        _ ≤ 7^i := Nat.pow_le_pow_right (by decide) hi
        _ ≤ 7^i*13^j := by
          simpa using Nat.mul_le_mul_left (7^i) (hp 13 j (by decide))
    · have hj : 0 < j := by omega
      calc
        7 ≤ 13^1 := by decide
        _ ≤ 13^j := Nat.pow_le_pow_right (by decide) hj
        _ ≤ 7^i*13^j := by
          simpa using Nat.mul_le_mul_right (13^j) (hp 7 i (by decide))
  unfold mixedS
  omega

def mixedLaw (i j : ℕ) : SteinerLaw (Fin (mixedHead i j)) := by
  let Q := (fanoLaw.power i).prod (thirteenLaw.power j)
  let E : ((Fin i → Fin 7) × (Fin j → Fin 13)) ≃ Fin (mixedHead i j) :=
    Fintype.equivFinOfCardEq (by simp [mixedHead])
  exact Q.reindex E

/-- Mixed arbitrary powers, not just a single pure power family. -/
theorem mixed_design (i j : ℕ) : ∃ m, Nonempty (Design (3*mixedS i j+1) m) := by
  rw [mixed_order]
  exact ⟨_,⟨designOfLaw _ (mixedLaw i j)⟩⟩

theorem mixed_grid {i j a b c r : ℕ} (h : 0 < i + j)
    (H : CatalogGate (mixedS i j) a b c r) : GridSpan a b c r := by
  obtain ⟨m,⟨D⟩⟩ := mixed_design i j
  exact catalog_gate_grid (mixed_pos h) D H

#print axioms productDesign
#print axioms mixed_grid
end
end RectangularH3.ShortPencil.Steiner
