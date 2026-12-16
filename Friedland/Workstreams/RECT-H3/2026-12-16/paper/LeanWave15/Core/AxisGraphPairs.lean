import AxisGraphControl
import NodalGeneric
import Mathlib.Tactic.LinearCombination

/-!
# Literal rank-one pairs in a coloured normal chart

There are three base rows and one genuine auxiliary row per extra
slot.  For that row we use a star of pair differences *centred at a
chosen real representative*.  No freely moving kernel, simple spectrum
hypothesis or independent parameters inside a normal are required.
-/
namespace RectangularH3.AxisGraph
open Nodal
noncomputable section

variable {B A G : Type} [Fintype B] [Fintype A] [DecidableEq B] [DecidableEq A]
variable (p : B ⊕ A → G) (r : G → B) (v : B ⊕ A → ℂ) (w : G → ℂ)

abbrev Row (A : Type) := Option (Option (Option A))
abbrev Extra (k : A) : Row A := some (some (some k))
abbrev Edge := {j : B // j ≠ r (p (.inl j))}
abbrev Star (k : A) := {j : B // j ≠ r (p (.inr k))}
abbrev Label := B ⊕ (Edge p r ⊕ (Σ k : A, Star p r k))

def left : Label p r → Row A → ℂ
  | .inl j, none => w (p (.inl j))
  | .inl j, some none => v (.inl j)
  | .inl _, some (some none) => 1
  | .inl _, some (some (some _)) => 0
  | .inr (.inl _), none => 1
  | .inr (.inl _), some _ => 0
  | .inr (.inr ⟨k,j⟩), none => -weight p v w (.inr k) (.inl j.val)
  | .inr (.inr ⟨_,_⟩), some none => 0
  | .inr (.inr ⟨_,_⟩), some (some none) => 0
  | .inr (.inr ⟨k,_⟩), some (some (some l)) => if l=k then 1 else 0

def atom (i j : B) : ℂ := if j=i then 1 else 0
def right : Label p r → B → ℂ
  | .inl j => atom j
  | .inr (.inl j) => fun l => atom j.val l - atom (r (p (.inl j.val))) l
  | .inr (.inr ⟨k,j⟩) => fun l => atom j.val l - atom (r (p (.inr k))) l

omit [Fintype A] [DecidableEq A] in
theorem atom_sum (i : B) (f : B → ℂ) : (∑ j, atom i j * f j) = f i := by
  simp [atom,ite_mul]

omit [Fintype A] [DecidableEq A] in
theorem diff_sum (i k : B) (f : B → ℂ) : (∑ j, (atom i j - atom k j) * f j) = f i-f k := by
  simp only [sub_mul,Finset.sum_sub_distrib,atom_sum]

omit [Fintype B] [DecidableEq B] in
theorem left_mark (i : B) (f : Row A → ℂ) :
    (∑ l, left p r v w (.inl i) l * f l) =
    w (p (.inl i)) * f none + (v (.inl i) * f (some none) + f (some (some none))) := by
  simp [Row,Fintype.sum_option,left]

omit [Fintype B] [DecidableEq B] in
theorem left_edge (i : Edge p r) (f : Row A → ℂ) :
    (∑ l, left p r v w (.inr (.inl i)) l * f l) = f none := by
  simp [Row,Fintype.sum_option,left]

omit [Fintype B] [DecidableEq B] in
theorem left_star (k : A) (j : Star p r k) (f : Row A → ℂ) :
    (∑ l, left p r v w (.inr (.inr ⟨k,j⟩)) l * f l) =
      -weight p v w (.inr k) (.inl j.val) * f none + f (Extra k) := by
  simp [Row,Fintype.sum_option,left,ite_mul,Extra]

variable {p r v w} {i : B} {F : B → Row A → ℂ}

theorem mark_zero (h : Ann (left p r v w) (right p r) (.inl i) F) (l : Row A) :
    F i l = 0 := by
  simpa only [right,atom_sum] using h.2.1 l

theorem radial_eq (h : Ann (left p r v w) (right p r) (.inl i) F) (j : B) :
    w (p (.inl j)) * F j none + (v (.inl j) * F j (some none) + F j (some (some none))) = 0 := by
  simpa only [right,atom_sum,left_mark] using h.1 (.inl j)

theorem base_eq (h : Ann (left p r v w) (right p r) (.inl i) F) (j : B) :
    F j none = F (r (p (.inl j))) none := by
  by_cases hj : j = r (p (.inl j))
  · exact congrArg (fun l => F l none) hj
  · apply sub_eq_zero.mp
    simpa only [right,diff_sum,left_edge] using h.1 (.inr (.inl ⟨j,hj⟩))

theorem star_eq (h : Ann (left p r v w) (right p r) (.inl i) F) (k : A) (j : B) :
    -weight p v w (.inr k) (.inl j) * F j none + F j (Extra k) =
    -weight p v w (.inr k) (.inl j) * F (r (p (.inr k))) none + F (r (p (.inr k))) (Extra k) := by
  by_cases hj : j = r (p (.inr k))
  · rw [hj]
  · apply sub_eq_zero.mp
    simpa only [right,diff_sum,left_star] using h.1 (.inr (.inr ⟨k,j,hj⟩))

theorem true_value (hv : Function.Injective v)
    (h : Ann (left p r v w) (right p r) (.inl i) F) (j : B) :
    F j (some none) =
      weight p v w (.inl j) (.inl i) * F (r (p (.inl j))) none := by
  rw [← base_eq h,weight,div_mul_eq_mul_div]
  by_cases hij : i = j
  · subst j
    rw [mark_zero h,mark_zero h,mul_zero,zero_div]
  · have hd : v (.inl i) - v (.inl j) ≠ 0 :=
      sub_ne_zero.mpr (fun he => hij (Sum.inl.inj (hv he)))
    apply (eq_div_iff hd).mpr
    have H := h.2.2 j
    rw [left_mark] at H
    linear_combination H - radial_eq h j

theorem extra_value (h : Ann (left p r v w) (right p r) (.inl i) F) (k : A) :
    F (r (p (.inr k))) (Extra k) =
      weight p v w (.inr k) (.inl i) * F (r (p (.inr k))) none := by
  have H := star_eq h k i
  rw [mark_zero h,mark_zero h,mul_zero,zero_add] at H
  linear_combination -H

def read (p : B ⊕ A → G) (r : G → B) : B ⊕ A → B × Row A
  | .inl j => (j,some none)
  | .inr k => (r (p (.inr k)),Extra k)

theorem read_eq (hv : Function.Injective v)
    (h : Ann (left p r v w) (right p r) (.inl i) F) (q : B ⊕ A) :
    F (read p r q).1 (read p r q).2 = weight p v w q (.inl i) * F (r (p q)) none := by
  cases q with
  | inl j => exact true_value hv h j
  | inr k => exact extra_value h k

theorem ann_zero_of_base (hv : Function.Injective v)
    (h : Ann (left p r v w) (right p r) (.inl i) F) (hz : ∀ g, F (r g) none = 0) : F = 0 := by
  have hb (j : B) : F j none = 0 := (base_eq h j).trans (hz _)
  have hq (j : B) : F j (some none) = 0 := by rw [true_value hv h, hz, mul_zero]
  funext j l
  rcases l with _|(_|(_|k))
  · exact hb j
  · exact hq j
  · simpa only [hb,hq,mul_zero,zero_add,Pi.zero_apply] using radial_eq h j
  · simpa only [hb,mul_zero,zero_add,extra_value h,hz,Pi.zero_apply] using star_eq h k j

#print axioms read_eq
#print axioms ann_zero_of_base
end
end RectangularH3.AxisGraph
