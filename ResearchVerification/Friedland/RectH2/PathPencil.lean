import ResearchVerification.Friedland.RectH2.SecondaryArithmetic

/-! Canonical pair of Kronecker paths from paper §4.
For left length l and right length s the actual pair block is
Y(i,j)=X(i,j)+X(i+1,j-1), with out-of-range entries zero.
Use padded functions to handle ALL edge cases (including zero lengths).
The finite parameters below are the original alternating anti-diagonals,
not a rank oracle. -/
namespace ResearchVerification.Friedland.RectH2.PathPencil

/-- Original input X is an (l+1)-by-s matrix, padded by zero. -/
def Supported (l s : ℕ) (X : ℕ → ℕ → ℂ) : Prop :=
  ∀ i j, l < i ∨ s ≤ j → X i j = 0

/-- The exact canonical output, including the right-edge zero convention. -/
def PairKernel (l s : ℕ) (X : ℕ → ℕ → ℂ) : Prop :=
  ∀ i, i < l → ∀ j, j ≤ s →
    X i j + (if j=0 then 0 else X (i+1) (j-1)) = 0

theorem next_row {l s : ℕ} {X : ℕ → ℕ → ℂ}
    (hs : Supported l s X) (hk : PairKernel l s X)
    {i : ℕ} (hi : i < l) (j : ℕ) :
    X (i+1) j = -X i (j+1) := by
  by_cases hj : j < s
  · have H := hk i hi (j+1) (by omega)
    have hpos : j+1 ≠ 0 := by omega
    simp only [hpos,if_false,Nat.add_sub_cancel] at H
    linear_combination H
  · have ha := hs (i+1) j (Or.inr (by omega))
    have hb := hs i (j+1) (Or.inr (by omega))
    rw [ha,hb,neg_zero]

/-- Every entry on the anti-diagonal is determined by its top entry. -/
theorem alternating {l s : ℕ} {X : ℕ → ℕ → ℂ}
    (hs : Supported l s X) (hk : PairKernel l s X) :
    ∀ i, i ≤ l → ∀ j, X i j = (-1:ℂ)^i*X 0 (i+j) := by
  intro i
  induction i with
  | zero =>
    intro _ j
    simp
  | succ i ih =>
    intro hi j
    rw [next_row hs hk (show i < l by omega) j,
      ih (by omega) (j+1),pow_succ]
    rw [show i+(j+1)=i+1+j by omega]
    ring

/-- Kernel coordinates occur precisely on anti-diagonals l ≤ d < s. -/
theorem kernel_iff {l s : ℕ} {X : ℕ → ℕ → ℂ}
    (hs : Supported l s X) :
    PairKernel l s X ↔
      ∃ Z : ℕ → ℂ, (∀ d, d < l ∨ s ≤ d → Z d=0) ∧
        ∀ i, i ≤ l → ∀ j, X i j=(-1:ℂ)^i*Z (i+j) := by
  constructor
  · intro hk
    refine ⟨X 0,?_,alternating hs hk⟩
    intro d hd
    rcases hd with hd | hd
    · have H := hk d hd 0 (Nat.zero_le _)
      simp at H
      have h := alternating hs hk d (by omega) 0
      rw [H,Nat.add_zero] at h
      have hh : (-1:ℂ)^d*X 0 d=0 := h.symm
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (by norm_num))
    · exact hs 0 d (Or.inr hd)
  · rintro ⟨Z,hZ,hX⟩ i hi j _
    by_cases hj : j=0
    · subst j
      rw [hX i (by omega) 0,Nat.add_zero,hZ i (Or.inl hi)]
      simp
    · rw [if_neg hj,hX i (by omega) j,hX (i+1) (by omega) (j-1),
        show i+1+(j-1)=i+j by omega,pow_succ]
      ring

/-- The actual free anti-diagonal coordinates. When s ≤ l the domain is
Fin 0, so no nonzero kernel variable can remain. -/
def paddedParameter (l s : ℕ) (z : Fin (s-l) → ℂ) (d : ℕ) : ℂ :=
  if h : l ≤ d ∧ d < s then z ⟨d-l,by omega⟩ else 0

def lift (l s : ℕ) (z : Fin (s-l) → ℂ) (i j : ℕ) : ℂ :=
  if i ≤ l then (-1:ℂ)^i*paddedParameter l s z (i+j) else 0

theorem lift_supported (l s : ℕ) (z : Fin (s-l) → ℂ) :
    Supported l s (lift l s z) := by
  intro i j h
  rcases h with hi | hj
  · simp [lift,not_le.mpr hi]
  · have hn : ¬(l ≤ i+j ∧ i+j < s) := by omega
    simp [lift,paddedParameter,hn]

theorem lift_kernel (l s : ℕ) (z : Fin (s-l) → ℂ) :
    PairKernel l s (lift l s z) := by
  apply (kernel_iff (lift_supported l s z)).mpr
  refine ⟨paddedParameter l s z,?_,?_⟩
  · intro d hd
    have hn : ¬(l ≤ d ∧ d < s) := by omega
    simp [paddedParameter,hn]
  · intro i hi j
    simp [lift,hi]

theorem lift_injective (l s : ℕ) : Function.Injective (lift l s) := by
  intro z w h
  funext d
  have hd : l+(d:ℕ) < s := by have H := d.isLt; omega
  have he : l ≤ l+(d:ℕ) ∧ l+(d:ℕ) < s := ⟨Nat.le_add_right _ _,hd⟩
  have H := congrFun (congrFun h 0) (l+d.val)
  have hi : (⟨l+d.val-l,by omega⟩ : Fin (s-l))=d := by
    apply Fin.ext
    simp
  simpa [lift,paddedParameter,he,hi] using H

theorem exists_lift {l s : ℕ} {X : ℕ → ℕ → ℂ}
    (hs : Supported l s X) (hk : PairKernel l s X) :
    ∃ z : Fin (s-l) → ℂ, lift l s z=X := by
  obtain ⟨Z,hZ,hX⟩ := (kernel_iff hs).mp hk
  let z : Fin (s-l) → ℂ := fun d => Z (l+d.val)
  refine ⟨z,?_⟩
  funext i j
  by_cases hi : i ≤ l
  · rw [hX i hi j]
    unfold lift
    rw [if_pos hi]
    by_cases h : l ≤ i+j ∧ i+j < s
    · have he : l+(i+j-l)=i+j := by omega
      simp [paddedParameter,h,z,he]
    · have hh : i+j < l ∨ s ≤ i+j := by omega
      rw [hZ _ hh]
      simp [paddedParameter,h]
  · have H := hs i j (Or.inl (lt_of_not_ge hi))
    simp [lift,hi,H]

/-- Exact parametrization of the canonical kernel by s-l variables.
This is a bijection of actual coordinates, not just a dimension bound. -/
noncomputable def kernelEquiv (l s : ℕ) :
    (Fin (s-l) → ℂ) ≃ {X : ℕ → ℕ → ℂ // Supported l s X ∧ PairKernel l s X} :=
  Equiv.ofBijective
    (fun z => ⟨lift l s z,lift_supported l s z,lift_kernel l s z⟩)
    ⟨fun _ _ h => lift_injective l s (congrArg Subtype.val h),by
      intro X
      obtain ⟨z,hz⟩ := exists_lift X.property.1 X.property.2
      exact ⟨z,Subtype.ext hz⟩⟩

/-- For the transposed pair equation interchange the path lengths
and the two matrix indices. Its anti-diagonal free coordinates are
therefore indexed by Fin(l-s), with the equivalent sign (-1)^j.
The paper's (-1)^i differs only by one fixed sign on each diagonal. -/
def Cokernel (l s : ℕ) :=
  {Y : ℕ → ℕ → ℂ // Supported s l (fun j i => Y i j) ∧
    PairKernel s l (fun j i => Y i j)}

noncomputable def cokernelEquiv (l s : ℕ) :
    (Fin (l-s) → ℂ) ≃ Cokernel l s :=
  (kernelEquiv s l).trans
    { toFun := fun X => ⟨fun i j => X.val j i,X.property⟩
      invFun := fun Y => ⟨fun j i => Y.val i j,Y.property⟩
      left_inv := by intro X; exact Subtype.ext (by rfl)
      right_inv := by intro Y; exact Subtype.ext (by rfl) }

#print axioms next_row
#print axioms alternating
#print axioms kernel_iff
#print axioms lift_injective
#print axioms exists_lift
#print axioms kernelEquiv
#print axioms cokernelEquiv
end ResearchVerification.Friedland.RectH2.PathPencil
