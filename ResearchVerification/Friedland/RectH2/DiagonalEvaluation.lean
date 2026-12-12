import ResearchVerification.Friedland.RectH2.ActualPathBlocks

/-! RECT-H2, 206ad431 §3.2: the actual diagonal evaluation on one
canonical path-pair kernel. The original factorization into a nonzero
scalar H and a polynomial in the cube of the node is proved here.
The generic nonvanishing of H is a separate chart-realization lemma. -/
namespace ResearchVerification.Friedland.RectH2.DiagonalEvaluation

open scoped BigOperators
open Matrix

/-- Rewrite the actual padded coordinate as a sum of literal
anti-diagonal selections. This also handles s ≤ t. -/
theorem parameter_sum (s t : ℕ) (z : Fin (s-t) → ℂ) (n : ℕ) :
    PathPencil.paddedParameter t s z n =
      ∑ d : Fin (s-t), if n=t+d.val then z d else 0 := by
  classical
  by_cases h : t≤n ∧ n<s
  · let d₀ : Fin (s-t) := ⟨n-t,by omega⟩
    have he : n=t+d₀.val := by dsimp [d₀]; omega
    rw [PathPencil.paddedParameter,dif_pos h]
    change z d₀ = _
    rw [Finset.sum_eq_single d₀]
    · rw [if_pos he]
    · intro d _ hd
      have hn : n≠t+d.val := by
        intro H
        apply hd
        apply Fin.ext
        omega
      rw [if_neg hn]
    · simp
  · rw [PathPencil.paddedParameter,dif_neg h]
    symm
    apply Finset.sum_eq_zero
    intro d _
    have hn : n≠t+d.val := by
      have H := d.isLt
      omega
    rw [if_neg hn]

/-- A fixed right coordinate j meets each free anti-diagonal at
exactly one permitted left coordinate. -/
theorem single_antidiagonal (s t : ℕ) (x : ℂ)
    (z : Fin (s-t) → ℂ) (j : Fin (t+1)) (d : Fin (s-t)) :
    (∑ a : Fin s, x^(3*a.val) *
      ((-1:ℂ)^j.val * (if j.val+a.val=t+d.val then z d else 0))) =
        ((-1:ℂ)^j.val*x^(3*(t-j.val))) * ((x^3)^d.val*z d) := by
  classical
  have hj : j.val≤t := by have H := j.isLt; omega
  have hd : d.val<s-t := d.isLt
  let a₀ : Fin s := ⟨t+d.val-j.val,by omega⟩
  have he : j.val+a₀.val=t+d.val := by dsimp [a₀]; omega
  rw [Finset.sum_eq_single a₀]
  · rw [if_pos he]
    have hp : 3*a₀.val=3*(t-j.val)+3*d.val := by dsimp [a₀]; omega
    rw [hp,pow_add,pow_mul x 3 d.val]
    ring
  · intro a _ ha
    have hn : j.val+a.val≠t+d.val := by
      intro H
      apply ha
      apply Fin.ext
      change a.val=a₀.val
      omega
    rw [if_neg hn,mul_zero,mul_zero]
  · simp

theorem sum_over_left (s t : ℕ) (x : ℂ) (z : Fin (s-t) → ℂ)
    (j : Fin (t+1)) :
    (∑ a : Fin s, x^(3*a.val)*PathPencil.lift t s z j.val a.val) =
      ((-1:ℂ)^j.val*x^(3*(t-j.val))) *
        (∑ d : Fin (s-t), (x^3)^d.val*z d) := by
  classical
  have hj : j.val≤t := by have H := j.isLt; omega
  calc
    _ = ∑ a : Fin s, ∑ d : Fin (s-t), x^(3*a.val) *
          ((-1:ℂ)^j.val * (if j.val+a.val=t+d.val then z d else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [PathPencil.lift,if_pos hj,parameter_sum,
        Finset.mul_sum,Finset.mul_sum]
    _ = ∑ d : Fin (s-t), ∑ a : Fin s, x^(3*a.val) *
          ((-1:ℂ)^j.val * (if j.val+a.val=t+d.val then z d else 0)) := by
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      exact single_antidiagonal s t x z j d

/-- The literal scalar H in the original evaluation formula. -/
noncomputable def detector (t : ℕ) (x : ℂ) (B : Fin (t+1) → ℂ) : ℂ :=
  ∑ j : Fin (t+1), (-1:ℂ)^j.val*x^(3*(t-j.val))*B j

theorem actual_factorization (s t : ℕ) (x : ℂ)
    (B : Fin (t+1) → ℂ) (z : Fin (s-t) → ℂ) :
    (∑ a : Fin s, x^(3*a.val) *
      (∑ j : Fin (t+1), PathPencil.lift t s z j.val a.val*B j)) =
        detector t x B * (∑ d : Fin (s-t), (x^3)^d.val*z d) := by
  calc
    _ = ∑ j : Fin (t+1), B j *
        (∑ a : Fin s, x^(3*a.val)*PathPencil.lift t s z j.val a.val) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp_rw [sum_over_left]
      unfold detector
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The original Vandermonde detection of the free anti-diagonals
on a genuine right group. No genericity of the projected entries is
assumed. The detector's nonzero values are explicit hypotheses. -/
theorem detect_block (s t m : ℕ)
    (x : Fin m → ℂ) (B : Fin m → Fin (t+1) → ℂ)
    (z : Fin (s-t) → ℂ) (hm : s-t≤m)
    (hx : Function.Injective (fun i => (x i)^3))
    (hH : ∀ i, detector t (x i) (B i)≠0)
    (hE : ∀ i, (∑ a : Fin s, (x i)^(3*a.val) *
      (∑ j : Fin (t+1), PathPencil.lift t s z j.val a.val*B i j))=0) :
    z=0 := by
  let v : Fin (s-t) → ℂ := fun i => (x (Fin.castLE hm i))^3
  have hv : Function.Injective v := by
    intro i j hij
    have H : Fin.castLE hm i=Fin.castLE hm j := hx hij
    apply Fin.ext
    exact congrArg Fin.val H
  apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hv
  intro i
  have H := hE (Fin.castLE hm i)
  rw [actual_factorization] at H
  exact (mul_eq_zero.mp H).resolve_left (hH _)

section Actual
open WeightedMoments ActualPathBlocks
variable {G H : Type} [Fintype H] [DecidableEq H]
abbrev Nodes (t : H → ℕ) := Σ h : H, Fin (3*t h+1)

/-- Actual column evaluation before selecting the left alpha rows. -/
noncomputable def diagonalArray (s : G → ℕ) (t : H → ℕ)
    (x : Nodes t → ℂ) (B : Matrix (Output t) (Nodes t) ℂ)
    (X : Matrix (Input s) (Output t) ℂ) : Matrix G (Nodes t) ℂ :=
  fun g n => ∑ a : Fin (s g), (x n)^(3*a.val)*(X*B) ⟨g,a⟩ n

/-- In a disjoint-support chart every node sees exactly its own
right group, so the actual array is the factorized block evaluation. -/
theorem group_entry (s : G → ℕ) (t : H → ℕ)
    (x : Nodes t → ℂ) (B : Matrix (Output t) (Nodes t) ℂ)
    (X : Matrix (Input s) (Output t) ℂ)
    (hsupp : ∀ (h h' : H), h≠h' → ∀ (j : Fin (t h'+1)) (i : Fin (3*t h+1)),
      B ⟨h',j⟩ ⟨h,i⟩=0)
    (g : G) (h : H) (i : Fin (3*t h+1)) :
    diagonalArray s t x B X g ⟨h,i⟩ =
      ∑ a : Fin (s g), (x ⟨h,i⟩)^(3*a.val) *
        (∑ j : Fin (t h+1), X ⟨g,a⟩ ⟨h,j⟩ * B ⟨h,j⟩ ⟨h,i⟩) := by
  unfold diagonalArray
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  apply Finset.sum_eq_single h
  · intro h' _ hh
    apply Finset.sum_eq_zero
    intro j _
    rw [hsupp h h' (Ne.symm hh) j i,mul_zero]
  · simp

/-- The actual E(X) is injective on the paired kernel at a right chart
with nonzero group detectors and distinct node cubes. This is exactly
the original dimension-cap hypothesis s_g-t_h ≤ 3t_h+1. -/
theorem actual_diagonal_injective [Fintype G] [DecidableEq G]
    (s : G → ℕ) (t : H → ℕ)
    (x : Nodes t → ℂ) (B : Matrix (Output t) (Nodes t) ℂ)
    (X : Matrix (Input s) (Output t) ℂ)
    (hsupp : ∀ (h h' : H), h≠h' → ∀ (j : Fin (t h'+1)) (i : Fin (3*t h+1)),
      B ⟨h',j⟩ ⟨h,i⟩=0)
    (hcap : ∀ (g : G) (h : H), s g-t h≤3*t h+1)
    (hx : ∀ h : H, Function.Injective (fun i : Fin (3*t h+1) => (x ⟨h,i⟩)^3))
    (hH : ∀ (h : H) (i : Fin (3*t h+1)),
      detector (t h) (x ⟨h,i⟩) (fun j => B ⟨h,j⟩ ⟨h,i⟩)≠0)
    (hX : paired s t X=0)
    (hE : diagonalArray s t x B X=0) :
    X=0 := by
  ext a b
  rcases a with ⟨g,a⟩
  rcases b with ⟨h,b⟩
  obtain ⟨z,hz⟩ := ActualPathBlocks.actual_kernel_parameters s t X hX g h
  have hentry (a : Fin (s g)) (b : Fin (t h+1)) :
      X ⟨g,a⟩ ⟨h,b⟩=PathPencil.lift (t h) (s g) z b.val a.val := by
    have H := hz b.val a.val
    rw [CanonicalMatrix.pad_at (t h) (s g) (block s t X g h) (b,a)] at H
    exact H
  have hd : z=0 := by
    apply detect_block (s g) (t h) (3*t h+1)
      (fun i => x ⟨h,i⟩) (fun i j => B ⟨h,j⟩ ⟨h,i⟩) z
      (hcap g h) (hx h) (hH h)
    intro i
    have HE := congrFun (congrFun hE g) ⟨h,i⟩
    rw [group_entry s t x B X hsupp g h i] at HE
    simp_rw [hentry] at HE
    exact HE
  rw [hentry,hd]
  by_cases H : t h≤b.val+a.val ∧ b.val+a.val<s g
  · simp [PathPencil.lift,PathPencil.paddedParameter,H]
  · simp [PathPencil.lift,PathPencil.paddedParameter,H]

end Actual

#print axioms parameter_sum
#print axioms single_antidiagonal
#print axioms sum_over_left
#print axioms actual_factorization
#print axioms detect_block
#print axioms group_entry
#print axioms actual_diagonal_injective
end ResearchVerification.Friedland.RectH2.DiagonalEvaluation
