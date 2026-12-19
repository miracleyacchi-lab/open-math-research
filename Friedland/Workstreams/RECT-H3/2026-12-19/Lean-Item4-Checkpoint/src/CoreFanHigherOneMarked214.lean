import CoreFanHigherColumns214

/-! The one-extra-mark path of CORE_FANS (h=q+1): keep donor
rows from the original core and take each newly appended row as the
predecessor of the next step. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Module Polynomial

universe u
variable {K I V Q : Type u} [Field K] [DecidableEq I]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup Q] [Module K Q]

def higherOldRow214 (i : I) : (n : ℕ) → HigherRows213 I n
  | 0 => i
  | n+1 => some (higherOldRow214 i n)

def higherLastRow214 (first : I) : (n : ℕ) → HigherRows213 I n
  | 0 => first
  | _+1 => none

def higherOneMarkedRows214 (base : (I → V) →ₗ[K] Q) (first : I)
    (donor : ℕ → I) (A : ℕ → Module.End K V) :
    (n : ℕ) → (HigherRows213 I n → V) →ₗ[K] Q
  | 0 => base
  | n+1 =>
    higherRowAppend214 (higherOneMarkedRows214 base first donor A n)
      (higherLastRow214 first n) (higherOldRow214 (donor n) n) (A n)

theorem higherOneMarked_closed214
    (base : (I → V) →ₗ[K] Q) (first : I) (donor : ℕ → I) (A : ℕ → Module.End K V)
    (N : ℕ) (hbase : HigherAllProducts213 base)
    (hA : ∀ n<N, (A n).charpoly.Splits ∧ ∃ u v : Polynomial K,
      u*(A n).charpoly+v*(A n).charpoly.derivative=1) :
    HigherAllProducts213 (higherOneMarkedRows214 base first donor A N) := by
  apply higherAllProducts_path213 _ hbase
  intro n hn
  obtain ⟨hs,u,v,hz⟩ := hA n hn
  exact ⟨higherLastRow214 first n, higherOldRow214 (donor n) n, A n, u, v, hs, hz, rfl⟩

omit [FiniteDimensional K V] in
theorem higherOneMarked_retains_old214
    (base : (I → V) →ₗ[K] Q) (first : I) (donor : ℕ → I) (A : ℕ → Module.End K V)
    (i : I) (v : V) (n : ℕ) :
    higherOneMarkedRows214 base first donor A n (Pi.single (higherOldRow214 i n) v) =
      base (Pi.single i v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change higherRowAppend214 (higherOneMarkedRows214 base first donor A n)
      (higherLastRow214 first n) (higherOldRow214 (donor n) n) (A n)
      (Pi.single (.some (higherOldRow214 i n)) v) = _
    rw [higherRowAppend_old214, ih]

omit [FiniteDimensional K V] in
theorem higherOneMarked_last214
    (base : (I → V) →ₗ[K] Q) (first : I) (donor : ℕ → I) (A : ℕ → Module.End K V)
    (v : V) (n : ℕ) :
    higherOneMarkedRows214 base first donor A n (Pi.single (higherLastRow214 first n) v) =
      base (Pi.single first v) + ∑ j ∈ Finset.range n, base (Pi.single (donor j) (A j v)) := by
  induction n with
  | zero =>
      simp only [higherOneMarkedRows214,higherLastRow214,Finset.range_zero,Finset.sum_empty,add_zero]
      rfl
  | succ n ih =>
    change higherRowAppend214 (higherOneMarkedRows214 base first donor A n)
      (higherLastRow214 first n) (higherOldRow214 (donor n) n) (A n) (Pi.single none v) = _
    rw [higherRowAppend_new214, ih, higherOneMarked_retains_old214, Finset.sum_range_succ, add_assoc]

#print axioms higherOneMarked_closed214
#print axioms higherOneMarked_last214
end RectangularH3.FortyEight.SmallWide
