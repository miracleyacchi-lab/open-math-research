import WideActualSharedStar
import PacketAssembly

namespace RectangularH3.Packet
open Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ}

/-- Each chosen row retains its literal first and second factors and its
actual third-axis vector.  In particular a shared row retains both axes. -/
abbrev WideRow (r a b c : ℕ) := RowKey r a b × Coords c

inductive WideBlockAllowed (owner : Fin r → Fin c) (P : ListOf r c) (e : Fin r → ℕ) :
    WideRow r a b c → Prop
  | radial (g : Fin c) (i : Fin r) : WideBlockAllowed owner P e ((.inl i,.inl i),axis g)
  | first (i : Fin r) (u : Fin a) : WideBlockAllowed owner P e ((.inr u,.inl i),axis (owner i))
  | second (i : Fin r) (v : Fin b) : WideBlockAllowed owner P e ((.inl i,.inr v),axis (owner i))
  | cross (i j : Fin r) (ho : owner i=owner j) (he : e i<e j) :
      WideBlockAllowed owner P e ((.inl i,.inl j),P i)
  | transpose (i j : Fin r) (ho : owner i=owner j) (he : e i<e j) :
      WideBlockAllowed owner P e ((.inl j,.inl i),P i)

theorem WideBlockAllowed.mem_ordered {owner : Fin r → Fin c} {P : ListOf r c} {e : Fin r → ℕ}
    {K : WideRow r a b c} (h : WideBlockAllowed owner P e K)
    (x : ListOf r a) (y : ListOf r b) :
    box (valAt x K.1.1) (valAt y K.1.2) K.2 ∈ wideOrderedRows x y (axis ∘ owner) P e := by
  let Z := axis ∘ owner
  cases h with
  | radial g i => exact Submodule.mem_sup_left (last_mem x y Z i (axis g))
  | first i u => exact Submodule.mem_sup_left (first_mem x y Z i (axis u))
  | second i v => exact Submodule.mem_sup_left (middle_mem x y Z i (axis v))
  | cross i j ho he => exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨i,j,congrArg axis ho,he,Or.inl rfl⟩)
  | transpose i j ho he => exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨i,j,congrArg axis ho,he,Or.inr rfl⟩)

abbrev WideBlockIndex {G : Type*} (classify : Fin c → G) (g : G) (a b : ℕ) :=
  Fin a × Fin b × {k : Fin c // classify k = g}

variable {G J : Type*} [DecidableEq G]
variable (classify : Fin c → G) (g : G) (T : J → WideRow r a b c)

def wideBlock (x : ListOf r a) (y : ListOf r b) : Matrix (WideBlockIndex classify g a b) J ℂ :=
  Matrix.of fun p j => box (valAt x (T j).1.1) (valAt y (T j).1.2) (T j).2 (p.1,p.2.1,p.2.2.val)

def wideBlockPoly : Matrix (WideBlockIndex classify g a b) J (MvPolynomial (Raw r a b) ℂ) :=
  Matrix.of fun p j =>
    (Sum.elim (fun l => X (l,.inl p.1)) (fun i => C (axis i p.1)) (T j).1.1) *
    (Sum.elim (fun l => X (l,.inr p.2.1)) (fun i => C (axis i p.2.1)) (T j).1.2) *
    C ((T j).2 p.2.2.val)

omit [DecidableEq G] in
theorem eval_wideBlock (w : Raw r a b → ℂ) :
    (wideBlockPoly classify g T).map (eval w) = wideBlock classify g T (rawY w) (rawZ w) := by
  ext p j
  simp only [Matrix.map_apply,wideBlockPoly,wideBlock,Matrix.of_apply,map_mul,box]
  cases (T j).1.1 <;> cases (T j).1.2 <;>
    simp [Sum.elim,valAt,rawY,rawZ,mul_assoc]

theorem wideBlock_chart [Fintype J]
    (h : ∃ x y, Function.Surjective (wideBlock classify g T x y).mulVec) :
    Chart (fun w => Function.Surjective (wideBlock classify g T (rawY w) (rawZ w)).mulVec) := by
  obtain ⟨x,y,hxy⟩ := h
  have ht : Function.Surjective ((wideBlockPoly classify g T).map (eval (pack x y))).mulVec := by
    rw [eval_wideBlock]
    exact hxy
  exact (chart_surjective _ _ ht).mono fun w hw => by rwa [eval_wideBlock] at hw

/-- Shared owners stay together in a joint physical block. Only blocks,
not the two sides of a shared row, get independent local witnesses.
Polynomial nonvanishing realizes the witnesses on the same raw factors. -/
theorem wide_grid_of_shared_block_recipes [Fintype G]
    {I : G → Type*} [∀ g, Fintype (I g)]
    (owner : Fin r → Fin c) (P : ListOf r c) (e : Fin r → ℕ) (he : ∀ i, 0 < e i)
    (R : ∀ g, I g → WideRow r a b c)
    (hR : ∀ g i, WideBlockAllowed owner P e (R g i))
    (hsupport : ∀ g i k, classify k ≠ g → (R g i).2 k = 0)
    (hr : ∀ g, ∃ x y, Function.Surjective (wideBlock classify g (R g) x y).mulVec) :
    GridSpan a b c r := by
  classical
  have h : Chart (fun w : Raw r a b → ℂ => ∀ q : G,
      Function.Surjective (wideBlock classify q (R q) (rawY w) (rawZ w)).mulVec) :=
    Chart.all fun q => wideBlock_chart classify q (R q) (hr q)
  obtain ⟨w,hw⟩ := h.ex
  let x : ListOf r a := rawY w
  let y : ListOf r b := rawZ w
  let S := wideOrderedRows x y (axis ∘ owner) P e
  apply wide_grid_of_ordered_rows x y (axis ∘ owner) P e he
  apply top_unique
  intro V _
  change V ∈ S
  let split (q : G) : Ambient a b c := fun k =>
    if classify k.2.2 = q then V k else 0
  have hq (q : G) : split q ∈ S := by
    obtain ⟨u,hu⟩ := hw q (fun k => V (k.1,k.2.1,k.2.2.val))
    have heq : split q = ∑ i, u i • box (valAt x (R q i).1.1) (valAt y (R q i).1.2) (R q i).2 := by
      ext p
      by_cases hclass : classify p.2.2 = q
      · have hh := congrFun hu (p.1,p.2.1,⟨p.2.2,hclass⟩)
        change (wideBlock classify q (R q) x y).mulVec u (p.1,p.2.1,⟨p.2.2,hclass⟩) = V p at hh
        rw [Matrix.mulVec_apply_eq_sum] at hh
        rw [show split q p = V p by simp [split,hclass],← hh]
        simp only [wideBlock, Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp [split,hclass,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,box,hsupport _ _ _ hclass]
    rw [heq]
    exact S.sum_mem fun i _ => S.smul_mem _ ((hR q i).mem_ordered x y)
  have hs : (∑ q, split q) = V := by
    ext p
    simp [split,Finset.sum_apply]
  rw [← hs]
  exact S.sum_mem fun q _ => hq q

#print axioms wide_grid_of_shared_block_recipes
end
end RectangularH3.Packet
