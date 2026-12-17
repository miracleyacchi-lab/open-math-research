import SecondPath142
import LowDeficitInterval127

namespace RectangularH3.Second
open scoped BigOperators

/-- Exact zero-based schedule of the arithmetic endpoint certificate:
all first factors, followed by all second factors, in mark-major order. -/
def state181 : ℕ → Nat
  | 0 => 1
  | k+1 => (1664525 * state181 k + 1013904223) % 4294967296

def coeff181 (i : ℕ) : ZMod 1009 := ((state181 (i+1) % 1009 : ℕ) : ZMod 1009)

def x181 (t : Fin 242) (i : Fin 13) : ZMod 1009 := coeff181 (13*t.val+i.val)
def y181 (t : Fin 242) (j : Fin 22) : ZMod 1009 := coeff181 (13*242+22*t.val+j.val)

def owner181 (k : Fin 181) : Fin 61 :=
  ⟨k.val / 3, by have := k.isLt; omega⟩
theorem owner181_support (k : Fin 181) (j : Fin 61) :
    (k.val*11 < (j.val+1)*33 ∧ j.val*33 < (k.val+1)*11) ↔ owner181 k = j := by
  rw [← Fin.val_inj]
  change _ ↔ k.val / 3 = j.val
  omega
theorem endpoint181_strict : Strict 13 22 181 := by
  constructor <;> decide
theorem endpoint181_expected : expected 13 22 181 = 242 := by decide
theorem endpoint181_deficit : deficit 13 22 181 = 44 := by decide
theorem endpoint181_liveHi : RectangularH3.LowDeficit127.liveHi 13 22 44 = 181 := by decide

/-- The first 60 blocks have three true slices and the last has one. -/
theorem owner181_members (k : Fin 181) (j : Fin 61) :
    owner181 k = j ↔ 3*j.val ≤ k.val ∧ k.val < 3*j.val+3 := by
  rw [← Fin.val_inj]
  change k.val / 3 = j.val ↔ _
  omega

theorem owner181_last (k : Fin 181) : owner181 k = ⟨60, by decide⟩ ↔ k.val = 180 := by
  rw [owner181_members]
  have h := k.isLt
  change 3 * 60 ≤ k.val ∧ k.val < 3 * 60 + 3 ↔ k.val = 180
  omega

#print axioms owner181_support
#print axioms endpoint181_expected
#print axioms endpoint181_liveHi
#print axioms owner181_last
end RectangularH3.Second
