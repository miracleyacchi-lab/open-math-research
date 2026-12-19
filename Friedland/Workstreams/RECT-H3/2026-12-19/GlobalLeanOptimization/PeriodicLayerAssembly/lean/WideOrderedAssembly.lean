import WideActualOrderedStars
import PacketAssembly

namespace RectangularH3.Packet
open Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

inductive WideAllowed (owner dest : Fin r → Fin c) (e : Fin r → ℕ) :
    Fin c → RowKey r a b → Prop
  | radial (g : Fin c) (i : Fin r) : WideAllowed owner dest e g (.inl i,.inl i)
  | first (i : Fin r) (u : Fin a) : WideAllowed owner dest e (owner i) (.inr u,.inl i)
  | second (i : Fin r) (v : Fin b) : WideAllowed owner dest e (owner i) (.inl i,.inr v)
  | cross (i j : Fin r) (ho : owner i=owner j) (he : e i<e j) :
      WideAllowed owner dest e (dest i) (.inl i,.inl j)
  | transpose (i j : Fin r) (ho : owner i=owner j) (he : e i<e j) :
      WideAllowed owner dest e (dest i) (.inl j,.inl i)

theorem WideAllowed.mem_ordered {owner dest : Fin r → Fin c} {e : Fin r → ℕ}
    {g : Fin c} {K : RowKey r a b} (h : WideAllowed owner dest e g K)
    (x : ListOf r a) (y : ListOf r b) :
    box (valAt x K.1) (valAt y K.2) (axis g) ∈
      wideOrderedRows x y (axis ∘ owner) (axis ∘ dest) e := by
  let Z := axis ∘ owner
  let P := axis ∘ dest
  cases h with
  | radial g i => exact Submodule.mem_sup_left (last_mem x y Z i (axis g))
  | first i u => exact Submodule.mem_sup_left (first_mem x y Z i (axis u))
  | second i v => exact Submodule.mem_sup_left (middle_mem x y Z i (axis v))
  | cross i j ho he => exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨i,j,congrArg axis ho,he,Or.inl rfl⟩)
  | transpose i j ho he => exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨i,j,congrArg axis ho,he,Or.inr rfl⟩)

/-- All slice-local surjectivity witnesses may use unrelated factor data:
generic minors combine them at one exact first/second configuration, then
the actual single-path result produces the bounded official grid. -/
theorem wide_grid_of_slice_recipes {I : Fin c → Type*} [∀ g, Fintype (I g)]
    (owner dest : Fin r → Fin c) (e : Fin r → ℕ) (he : ∀ i, 0 < e i)
    (T : ∀ g, I g → RowKey r a b) (hT : ∀ g i, WideAllowed owner dest e g (T g i))
    (hr : ∀ g, ∃ x y, Function.Surjective (block (T g) x y).mulVec) :
    GridSpan a b c r := by
  classical
  have h : Chart (fun w : Raw r a b → ℂ => ∀ g,
      Function.Surjective (block (T g) (rawY w) (rawZ w)).mulVec) :=
    Chart.all fun g => block_chart (T g) (hr g)
  obtain ⟨w,hw⟩ := h.ex
  let x : ListOf r a := rawY w
  let y : ListOf r b := rawZ w
  let S := wideOrderedRows x y (axis ∘ owner) (axis ∘ dest) e
  apply wide_grid_of_ordered_rows x y (axis ∘ owner) (axis ∘ dest) e he
  apply top_unique
  intro V _
  change V ∈ S
  have hslice (g : Fin c) : (fun p : Fin a × Fin b × Fin c =>
      V (p.1,p.2.1,g) * axis g p.2.2) ∈ S := by
    obtain ⟨u,hu⟩ := hw g (fun q => V (q.1,q.2,g))
    have hsum : (fun p : Fin a × Fin b × Fin c => V (p.1,p.2.1,g) * axis g p.2.2) =
      ∑ i, u i • box (valAt x (T g i).1) (valAt y (T g i).2) (axis g) := by
      ext p
      have hEq := congrFun hu (p.1,p.2.1)
      change (block (T g) x y).mulVec u (p.1,p.2.1) = V (p.1,p.2.1,g) at hEq
      rw [Matrix.mulVec_apply_eq_sum] at hEq
      simp only [box,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hEq,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [block,Matrix.of_apply]
      ring
    rw [hsum]
    exact S.sum_mem fun i _ => S.smul_mem _ ((hT g i).mem_ordered x y)
  have hs : (∑ g, (fun p : Fin a × Fin b × Fin c => V (p.1,p.2.1,g) * axis g p.2.2)) = V := by
    ext p
    simp [Finset.sum_apply,axis,mul_ite]
  rw [← hs]
  exact S.sum_mem fun g _ => hslice g

#print axioms wide_grid_of_slice_recipes
end
end RectangularH3.Packet
