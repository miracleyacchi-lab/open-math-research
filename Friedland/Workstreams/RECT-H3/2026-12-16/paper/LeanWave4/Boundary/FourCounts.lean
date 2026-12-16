import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-! Four fixed routing colors. Counts are checked symbolically; any uses of
decide concern only the 4 × 2 table of colors, not tensor formats. -/
namespace RectangularH3.Four
open scoped BigOperators

def target (z : Fin 4) (l : Fin 2) : Fin 4 :=
  match z.val,l.val with
  | 0,0 => 2
  | 0,_ => 3
  | 1,0 => 2
  | 1,_ => 3
  | 2,0 => 0
  | 2,_ => 3
  | _,0 => 1
  | _,_ => 2

def backup (z : Fin 4) : Fin 4 := if z = 2 then 1 else 0

theorem target_ne (z : Fin 4) (l : Fin 2) : target z l ≠ z := by
  fin_cases z <;> fin_cases l <;> decide

theorem target_inj (z : Fin 4) : Function.Injective (target z) := by
  fin_cases z <;> decide

theorem backup_ne (z : Fin 4) (h : 2 ≤ z.val) (l : Fin 2) : backup z ≠ target z l := by
  fin_cases z <;> fin_cases l <;> first | contradiction | decide

def marks (x y : ℕ) (z : Fin 4) : ℕ :=
  match z.val with
  | 0 | 1 => 1
  | 2 => x
  | _ => y

def incoming (x y : ℕ) (z : Fin 4) : ℕ :=
  match z.val with
  | 0 => x
  | 1 => y
  | 2 => y+2
  | _ => x+2

abbrev Stamps (x y : ℕ) := Σ z : Fin 4, Fin (marks x y z)
abbrev Slots (x y : ℕ) := Stamps x y × Fin 2
def slotTarget {x y : ℕ} (j : Slots x y) : Fin 4 := target j.1.1 j.2
abbrev Receives (x y : ℕ) (z : Fin 4) := { j : Slots x y // slotTarget j = z }

theorem cardStamps (x y : ℕ) : Fintype.card (Stamps x y) = x+y+2 := by
  change Fintype.card (Σ z : Fin 4, Fin (marks x y z)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [Fin.sum_univ_succ,marks]
  omega

theorem cardSlots (x y : ℕ) : Fintype.card (Slots x y) = 2*(x+y+2) := by
  change Fintype.card (Stamps x y × Fin 2) = _
  rw [Fintype.card_prod,cardStamps,Fintype.card_fin,Nat.mul_comm]

theorem cardTarget (x y : ℕ) (z : Fin 4) :
    Fintype.card (Receives x y z) = incoming x y z := by
  classical
  let e : Receives x y z ≃ (Σ k : Fin 4, Fin (marks x y k) × { l : Fin 2 // target k l = z }) :=
    ⟨fun ⟨⟨⟨k,i⟩,l⟩,h⟩ => ⟨k,i,⟨l,h⟩⟩,
      fun ⟨k,i,⟨l,h⟩⟩ => ⟨⟨⟨k,i⟩,l⟩,h⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_sigma]
  have h (k z : Fin 4) : Fintype.card {l : Fin 2 // target k l = z} =
      (if target k 0 = z then 1 else 0) + (if target k 1 = z then 1 else 0) := by
    rw [Fintype.card_subtype,Finset.card_filter,Fin.sum_univ_two]
  simp only [Fintype.card_prod,Fintype.card_fin,h,Fin.sum_univ_succ]
  fin_cases z <;> simp [incoming,target,marks] <;> omega

structure GroupSizes (x y b : ℕ) where
  dim : Fin 4 → ℕ
  hmin : ∀ z, marks x y z ≤ dim z
  hmax : ∀ z, dim z + 1 ≤ incoming x y z
  hsum : ∑ z, dim z = b

def sizes (x y b : ℕ) (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ x+1)
    (hlo : x+y+2 ≤ b) (hhi : b ≤ 2*(x+y)) : GroupSizes x y b := by
  let d := b-(x+y+2)
  let u := min d (x-2)
  let v := min (d-u) (y-2)
  let w := min (d-u-v) (y+1-x)
  let z := d-u-v-w
  have hfits : z ≤ x+1-y := by
    dsimp only [z,w,v,u,d]
    omega
  let D (k : Fin 4) : ℕ := match k.val with
    | 0 => 1+u
    | 1 => 1+v
    | 2 => x+w
    | _ => y+z
  refine ⟨D,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [D,marks]
  · intro i
    fin_cases i <;> simp [D,incoming,u,v,w] <;> omega
  · simp [D,Fin.sum_univ_succ]
    dsimp only [z,w,v,u,d]
    omega

end RectangularH3.Four
