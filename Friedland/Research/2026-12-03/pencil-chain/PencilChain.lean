import Mathlib

/-!
Offline helper candidate. This is not a proof of Friedland's conjecture.
It has not been compiled in the producing environment.
-/
namespace FriedlandPencilChain

variable {K V Y : Type*} [Field K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup Y] [Module K Y]

/-- Descending sequence of possible continuations; sign is immaterial to images. -/
def seq (A B : V →ₗ[K] Y) : ℕ → Submodule K V
  | 0 => ⊤
  | n + 1 => ((seq A B n).map A).comap B

theorem mem_seq_succ (A B : V →ₗ[K] Y) (n : ℕ) (x : V) :
    x ∈ seq A B (n + 1) ↔ ∃ y, y ∈ seq A B n ∧ A y = B x := by
  change B x ∈ (seq A B n).map A ↔ _
  rw [Submodule.mem_map]

/-- One step of descent. -/
theorem seq_step (A B : V →ₗ[K] Y) :
    ∀ n : ℕ, seq A B (n + 1) ≤ seq A B n := by
  intro n
  induction n with
  | zero => exact le_top
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy, hxy⟩ := (mem_seq_succ A B (n + 1) x).mp hx
    exact (mem_seq_succ A B n x).mpr ⟨y, ih hy, hxy⟩

/-- Equality of the image spaces is sufficient for stabilization of the next step. -/
theorem image_stable (A B : V →ₗ[K] Y) (n : ℕ)
    (h : (seq A B (n+1)).map A = (seq A B n).map A) :
    seq A B (n+2) = seq A B (n+1) := by
  change ((seq A B (n+1)).map A).comap B = ((seq A B n).map A).comap B
  rw [h]

/-- Once two successive subspaces are equal, all subsequent ones are equal. -/
theorem stable_all (A B : V →ₗ[K] Y) (n : ℕ)
    (h : seq A B (n+1) = seq A B n) (k : ℕ) :
    seq A B (n+k) = seq A B n := by
  induction k with
  | zero => simp
  | succ k ih =>
    change ((seq A B (n+k)).map A).comap B = seq A B n
    rw [ih]
    exact h

/-- Finite continuation of a coefficient vector for the sign convention A - tB. -/
def LiftChain (A B : V →ₗ[K] Y) : ℕ → V → Prop
  | 0, _ => True
  | n+1, x => ∃ y, A y = B x ∧ LiftChain A B n y

theorem lift_iff_mem (A B : V →ₗ[K] Y) (n : ℕ) (x : V) :
    LiftChain A B n x ↔ x ∈ seq A B n := by
  induction n generalizing x with
  | zero => simp [LiftChain, seq]
  | succ n ih =>
    rw [mem_seq_succ]
    change (∃ y, A y = B x ∧ LiftChain A B n y) ↔ _
    constructor
    · rintro ⟨y, h, hy⟩
      exact ⟨y, (ih y).mp hy, h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨y, h, (ih y).mpr hy⟩

/-- Possible leading coefficients also have to belong to the initial kernel. -/
def leading (A B : V →ₗ[K] Y) (n : ℕ) : Submodule K V :=
  LinearMap.ker A ⊓ seq A B n

theorem leading_iff (A B : V →ₗ[K] Y) (n : ℕ) (x : V) :
    x ∈ leading A B n ↔ A x = 0 ∧ LiftChain A B n x := by
  change x ∈ LinearMap.ker A ⊓ seq A B n ↔ _
  rw [Submodule.mem_inf, LinearMap.mem_ker, lift_iff_mem]

/-- A stable continuation space admits one further continuation inside itself. -/
theorem stable_continuation (A B : V →ₗ[K] Y) (n : ℕ)
    (h : seq A B (n+1) = seq A B n) (x : V) (hx : x ∈ seq A B n) :
    ∃ y, y ∈ seq A B n ∧ A y = B x := by
  have hx' : x ∈ seq A B (n+1) := by rw [h]; exact hx
  exact (mem_seq_succ A B n x).mp hx'

/-- Elementary termination of a decreasing finite-dimensional rank counter. -/
theorem bounded_descent (d : ℕ → ℕ) (h : ∀ n, d (n+1) ≤ d n) :
    ∃ n ≤ d 0, d (n+1) = d n := by
  by_contra hn
  have hs : ∀ k : ℕ, k ≤ d 0 → d (k+1) < d k := by
    intro k hk
    have hne : d (k+1) ≠ d k := fun he => hn ⟨k,hk,he⟩
    have hm := h k
    omega
  have hb : ∀ k : ℕ, k ≤ d 0 + 1 → d k + k ≤ d 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ d 0 := by omega
      have hl := ih (by omega)
      have hlt := hs k hk'
      omega
  have hbad := hb (d 0+1) (by omega)
  omega

/-- Exact quadratic companion elimination, on elements of the two block kernels. -/
theorem quadratic_elimination (A B C : V →ₗ[K] Y) (t : K) (x y : V) :
    (A x + t • B x + t • C y = 0 ∧ y - t • x = 0) ↔
      (A x + t • B x + (t*t) • C x = 0 ∧ y = t • x) := by
  constructor
  · rintro ⟨h, hy⟩
    have hy' : y = t • x := sub_eq_zero.mp hy
    rw [hy', map_smul, smul_smul] at h
    exact ⟨h,hy'⟩
  · rintro ⟨h, hy⟩
    constructor
    · rw [hy, map_smul, smul_smul]
      exact h
    · exact sub_eq_zero.mpr hy

/-- Numerator inequalities establishing the expected rank c+1 at the boundary. -/
theorem boundary_ceiling_bounds (a b c : ℤ) (ha : 4 ≤ a) (hb : a ≤ b)
    (hc : c = (a-1)*(b-1)) :
    c*(a+b+c-2) < a*b*c ∧ a*b*c ≤ (c+1)*(a+b+c-2) := by
  have hD : a+b+c-2 = a*b-1 := by rw [hc]; ring
  have ha' : 0 < a-1 := by omega
  have hb' : 0 < b-1 := by omega
  have hp : 0 < c := by rw [hc]; exact mul_pos ha' hb'
  have hdiff : a*b-1-c = a+b-2 := by rw [hc]; ring
  constructor
  · rw [hD]
    nlinarith
  · rw [hD]
    nlinarith

end FriedlandPencilChain
