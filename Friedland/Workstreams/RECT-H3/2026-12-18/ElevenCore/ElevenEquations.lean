import Mathlib

namespace RectangularH3.ElevenCore

abbrev F := ZMod 1009
def blockTypes : List (ℕ × ℕ) := [(1,3),(3,10),(2,7),(3,11),(1,4)]

def nextSeed (s : ℕ) : ℕ := (s * 48271) % 2147483647
def coordinates : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, s => nextSeed s % 1009 :: coordinates n (nextSeed s)

def coord (n : ℕ) (s : ℕ) (j : ℕ) : F :=
  ((coordinates n s)[j]?.getD 0 : ℕ)

def first (n s j u : ℕ) : F := coord ((8+n)*(j+1)) s ((8+n)*j+u)
def second (n s j v : ℕ) : F := coord ((8+n)*(j+1)) s ((8+n)*j+8+v)

/-- Literal homogeneous equations of ELEVEN §1, over the replay field.
The diagonal singularity equation is imposed only for the same block. -/
def OrderedKernel (n h m k : ℕ) (diag : Bool)
    (Z : Fin (8*n-h) → Fin 8 → Fin m → F) : Prop :=
  let t := if diag then 1 else 2001
  (∀ j : Fin (8*n-h), ∀ q : Fin (8*m-k),
    (∑ u : Fin 8, ∑ v : Fin m,
      first m t q.val u.val * second m t q.val v.val * Z j u v) = 0) ∧
  (∀ j : Fin (8*n-h), ∀ v : Fin m,
    (∑ u : Fin 8, first n 1 j.val u.val * Z j u v) = 0) ∧
  (diag = true → ∀ j : Fin (8*n-h), ∀ u : Fin 8,
    (∑ v : Fin m, second n 1 j.val v.val * Z j u v) = 0) ∧
  (∀ w : Fin n, ∀ i : Fin 8, i.val < 6 → ∀ v : Fin m,
    (∑ j : Fin (8*n-h),
      first n 1 j.val i.val * second n 1 j.val w.val * Z j i v) = 0) ∧
  (∀ w : Fin n, ∀ i : Fin 8, 6 ≤ i.val → ∀ u : Fin 8, ∀ v : Fin m,
    (∑ j : Fin (8*n-h),
      first n 1 j.val i.val * second n 1 j.val w.val * Z j u v) = 0)

/-- The exact finite linear-algebra obligation; no rank assertion is assumed. -/
def OrderedFullRank (n h m k : ℕ) (diag : Bool) : Prop :=
  ∀ Z : Fin (8*n-h) → Fin 8 → Fin m → F,
    OrderedKernel n h m k diag Z → Z = 0

end RectangularH3.ElevenCore
