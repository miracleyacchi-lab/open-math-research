import FBCertPair04Kernels
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBCertPair04
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
def kindVData : Array Nat := #[
  0x1,
  0x1,
  0x1,
  0x1,
  0x1
]
def kindV (i : Fin 5) : Nat := kindVData[i.val]!
theorem kindBound : ∀ i : Fin 5, kindV i < 4 := by decide +kernel
def kind (i : Fin 5) : Fin 4 := ⟨kindV i, kindBound i⟩
def labVData : Array Nat := #[
  0x0,
  0x0,
  0x0,
  0x0,
  0x0
]
def labV (i : Fin 5) : Nat := labVData[i.val]!
theorem labBound : ∀ i : Fin 5, labV i < 20 := by decide +kernel
def lab (i : Fin 5) : Fin 20 := ⟨labV i, labBound i⟩
def ciVData : Array Nat := #[
  0x0,
  0x0,
  0x0,
  0x0,
  0x0
]
def ciV (i : Fin 5) : Nat := ciVData[i.val]!
theorem ciBound : ∀ i : Fin 5, ciV i < 25 := by decide +kernel
def ci (i : Fin 5) : Fin 25 := ⟨ciV i, ciBound i⟩
def cjVData : Array Nat := #[
  0x0,
  0x0,
  0x0,
  0x0,
  0x0
]
def cjV (i : Fin 5) : Nat := cjVData[i.val]!
theorem cjBound : ∀ i : Fin 5, cjV i < 1 := by decide +kernel
def cj (i : Fin 5) : Fin 1 := ⟨cjV i, cjBound i⟩
def ownVData : Array Nat := #[
  0x0,
  0x0,
  0x0,
  0x0,
  0x0
]
def ownV (i : Fin 5) : Nat := ownVData[i.val]!
theorem ownBound : ∀ i : Fin 5, ownV i < 25 := by decide +kernel
def own (i : Fin 5) : Fin 25 := ⟨ownV i, ownBound i⟩
def raVData : Array Nat := #[
  0x0,
  0x1,
  0x2,
  0x3,
  0x4
]
def raV (i : Fin 5) : Nat := raVData[i.val]!
theorem raBound : ∀ i : Fin 5, raV i < 25 := by decide +kernel
def ra (i : Fin 5) : Fin 25 := ⟨raV i, raBound i⟩
def rbVData : Array Nat := #[
  0x0,
  0x0,
  0x0,
  0x0,
  0x0
]
def rbV (i : Fin 5) : Nat := rbVData[i.val]!
theorem rbBound : ∀ i : Fin 5, rbV i < 1 := by decide +kernel
def rb (i : Fin 5) : Fin 1 := ⟨rbV i, rbBound i⟩
/-- Every selected row is an actual ordinary B/A velocity or an allowed
exclusive-cell B/A precomposition. The original marked receiver row is 0.
Ordinary A occurs only in same-block tests. -/
theorem actual_ownership : ∀ i : Fin 5,
  (kind i).val=0 ∨ ((kind i).val=1 ∧ true=true) ∨
  (((ci i).val<6 ∧ 0≤(cj i).val ∧ own i=ci i) ∨
    (0=1 ∧ 6≤(ci i).val ∧ (cj i).val=0 ∧ (own i).val=0)) ∧
  (((kind i).val=2 ∧ ra i=own i) ∨
    ((kind i).val=3 ∧ 0=1 ∧ (own i).val=0 ∧ ra i≠own i ∧ (rb i).val=0)) := by decide +kernel
def VNat (l : Fin 20) (i : Fin 5) : Nat :=
  if (kind i).val<2 then if l=lab i then 1 else 0 else X l (ci i)*Y l (cj i)
def WNat (j : Fin 25) (i : Fin 5) : Nat :=
  if (kind i).val=0 then if recvB j=rb i then X (lab i) (recvA j) else 0
  else if (kind i).val=1 then if recvA j=ra i then Y (lab i) ⟨(recvB j).val%1,by omega⟩ else 0
  else if recvA j=ra i ∧ recvB j=rb i then 1 else 0
def v (i : Fin 5) (l : Fin 20) : K := VNat l i
def w (i : Fin 5) (j : Fin 25) : K := WNat j i
def Corr (i : Fin 5) := outer (v i) (w i)
def flatEquiv : Fin 1 × Fin 5 ≃ Fin 5 where
  toFun j := ⟨j.1.val*5+j.2.val, by have := j.1.isLt; have := j.2.isLt; omega⟩
  invFun i := (⟨i.val/5, by omega⟩, ⟨i.val%5, by omega⟩)
  left_inv := by
    rintro ⟨j,g⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    dsimp only
    omega
end RectangularH3.FBOriginalV24.FBCertPair04
