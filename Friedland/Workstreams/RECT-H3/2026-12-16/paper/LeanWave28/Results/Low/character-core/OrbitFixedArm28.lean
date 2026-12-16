import CyclicMultiBlock24

/-!
An uncompressed tangent arm can be reconstructed from independent solves
in different character degrees.  A free prototype uses a full orbit, but a
homogeneous fixed prototype uses just one label.  No assumption that the
three axes are partitioned into equal-dimensional characters is made.
-/
namespace RectangularH3.OrbitFixed28

open CyclicMultiBlock24
variable {F : Type*} [Field F]
variable {a b c n s f : ℕ}

abbrev Proto (s f : ℕ) := Fin s ⊕ Fin f
abbrev Label (s n f : ℕ) := (Fin s × Fin n) ⊕ Fin f

def homogeneous (B : Fin b → Fin n) (β : Fin f → Fin n)
    (y : Proto s f → Fin b → F) : Prop :=
  ∀ t j, y (.inr t) j ≠ 0 → B j = β t

def orbit (K : Fin n → Fin n → F) (B : Fin b → Fin n)
    (y : Proto s f → Fin b → F) : Label s n f → Fin b → F
  | .inl (t,d), j => K d (B j) * y (.inl t) j
  | .inr t, j => y (.inr t) j

def arm {ι : Type*} [Fintype ι]
    (u : ι → Fin a → F) (y : ι → Fin b → F) (z : ι → Fin c → F)
    (i : Fin a) (j : Fin b) (k : Fin c) : F :=
  ∑ l, u l i * y l j * z l k

/-- Simultaneous interpolation of a complete velocity arm. The values for
fixed labels depend only on the varied coordinate, never on the target row. -/
theorem lift_arm
    (K : Fin n → Fin n → F)
    (hm : ∀ d e e', K d (e+e') = K d e * K d e')
    (hs : Function.Surjective (tableMap K))
    (A : Fin a → Fin n) (B : Fin b → Fin n) (C : Fin c → Fin n)
    (β γ : Fin f → Fin n)
    (y : Proto s f → Fin b → F) (z : Proto s f → Fin c → F)
    (hy : homogeneous B β y) (hz : homogeneous C γ z)
    (U : Fin n → Proto s f → Fin a → F) :
    ∃ u : Label s n f → Fin a → F, ∀ i j k,
      arm u (orbit K B y) (orbit K C z) i j k =
      arm (U (A i + (B j + C k))) y z i j k := by
  classical
  choose V hV using fun (t : Fin s) (i : Fin a) =>
    hs (fun e => U (A i + e) (.inl t) i)
  let u : Label s n f → Fin a → F
    | .inl (t,d), i => V t i d
    | .inr t, i => U (A i + (β t + γ t)) (.inr t) i
  refine ⟨u, ?_⟩
  intro i j k
  unfold arm
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro t _
    have he : (∑ d, K d (B j + C k) * V t i d) = U (A i + (B j+C k)) (.inl t) i :=
      congrFun (hV t i) (B j + C k)
    rw [← he, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    simp only [u, orbit, hm]
    ac_rfl
  · apply Finset.sum_congr rfl
    intro t _
    by_cases ej : y (.inr t) j = 0
    · simp only [orbit, ej, mul_zero, zero_mul]
    by_cases ek : z (.inr t) k = 0
    · simp only [orbit, ek, mul_zero]
    simp only [u, orbit, hy t j ej, hz t k ek]

#print axioms lift_arm
end RectangularH3.OrbitFixed28
