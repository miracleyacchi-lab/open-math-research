import CenteredAugmented117
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A concrete sparse polynomial presentation of a CENTERED receiver.
Every charge has independent coefficient variables in the donor labels
and successor labels, not independent choices of middle coordinates. -/
namespace RectangularH3.Centered
open Packet Matrix MvPolynomial
noncomputable section
variable {a b c r : ℕ} {L : Motion a r} {g : Fin a}

inductive Basic (L : Motion a r) (b c : ℕ) (g : Fin a) : RowKey r b c → Prop where
  | ordinary (i : Fin r) : Basic L b c g (.inl i, .inl i)
  | middle (i : Fin r) (j : Fin b) (hx : L.x i = axis g) :
      Basic L b c g (.inr j,.inl i)
  | third (i : Fin r) (k : Fin c) (hx : L.x i = axis g) :
      Basic L b c g (.inl i,.inr k)
  | full (i j : Fin r) (ho : L.x j = L.x i) (hf : L.f j = L.f i)
      (hd : L.f i = axis g) : Basic L b c g (.inl j,.inl i)

theorem Basic.mem {key : RowKey r b c} (h : Basic L b c g key)
    (y : ListOf r b) (z : ListOf r c) :
    box (axis g) (valAt y key.1) (valAt z key.2) ∈ L.space y z := by
  cases h with
  | ordinary i => exact L.base y z (first_mem _ _ _ i _)
  | middle i j hx => rw [←hx]; exact L.base y z (middle_mem _ _ _ i _)
  | third i k hx => rw [←hx]; exact L.base y z (last_mem _ _ _ i _)
  | full i j ho hf hd => rw [←hd]; exact L.full y z i j ho hf

/-- For a pure output omit lower-price labels and the other equal-price
leaders; for a tail mixture keep every core and every non-earlier tail.
Successor labels compensate the actual pivot at that evaluation. -/
structure Charge (L : Motion a r) (g : Fin a) where
  i : Fin r
  m : ℕ
  s : ℕ
  j : Fin m → Fin r
  u : Fin s → Fin r
  t : ℕ
  scale : Fin m → ℂ
  ho : ∀ l, L.x (j l) = L.x i
  hf : ∀ l, L.f (j l) = L.f i
  hu : ∀ l, L.x (u l) = L.f i
  hc : ∀ l, j l ≠ i → t ≤ L.cost i (j l)
  assigned : ∀ l, L.active i (j l) t = scale l • axis g

namespace Charge
variable (A : Charge L g)
abbrev Index := Fin A.m ⊕ Fin A.s
def row : A.Index → Fin r := Sum.elim A.j A.u
def factor : A.Index → ℂ := Sum.elim A.scale 0

theorem mem (y : ListOf r b) (z : ListOf r c) (w : A.Index → ℂ)
    (h : (∑ l, w l • y (A.row l)) = 0) :
    (∑ l, w l • A.factor l • box (axis g) (y (A.row l)) (z A.i)) ∈ L.space y z := by
  rw [Fintype.sum_sum_type] at h ⊢
  simp only [row,factor,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_smul,smul_zero,
    Finset.sum_const_zero,add_zero] at h ⊢
  have hs : (∑ l, w (.inl l) • y (A.j l)) ∈ ownerSpan L.x y (L.f A.i) := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact (ownerSpan L.x y (L.f A.i)).neg_mem
      ((ownerSpan L.x y (L.f A.i)).sum_mem fun l _ =>
        (ownerSpan L.x y (L.f A.i)).smul_mem _ (Submodule.subset_span ⟨_,A.hu l,rfl⟩))
  have hp := owner_rows L.x y z (L.f A.i) (z A.i) hs
  rw [Submodule.mem_comap,map_sum] at hp
  simp_rw [map_smul] at hp
  have hh := L.charged y z A.i A.j A.t A.ho A.hf
    (fun l => w (.inl l)) hp (fun l hj _ => A.hc l hj)
  simp_rw [A.assigned,box_smul] at hh
  exact hh
end Charge

structure Receiver (L : Motion a r) (b c : ℕ) (g : Fin a) where
  n : ℕ
  p : ℕ
  basic : Fin n → RowKey r b c
  allowed : ∀ l, Basic L b c g (basic l)
  packet : Fin p → Charge L g

namespace Receiver
variable (R : Receiver L b c g)
abbrev Src := Fin R.n ⊕ (Σ h, (R.packet h).Index)
abbrev Eqn := Fin R.p × Fin b

def key : R.Src → RowKey r b c := Sum.elim R.basic
  (fun h => (.inl ((R.packet h.1).row h.2), .inl (R.packet h.1).i))

def factor : R.Src → ℂ :=
  Sum.elim (fun _ => 1) (fun h => (R.packet h.1).factor h.2)

def B : Matrix (Fin b × Fin c) R.Src (MvPolynomial (Raw r b c) ℂ) :=
  Matrix.of fun q l => C (R.factor l) * blockPoly R.key q l

def D : Matrix R.Eqn R.Src (MvPolynomial (Raw r b c) ℂ) :=
  Matrix.of fun q => Sum.elim (fun _ => 0)
    (fun h => if q.1 = h.1 then X ((R.packet h.1).row h.2,.inl q.2) else 0)

theorem equation (v : Raw r b c → ℂ) (w : R.Src → ℂ) (k : Fin R.p) (i : Fin b) :
    (R.D.map (eval v)).mulVec w (k,i) =
      (∑ j, w (.inr ⟨k,j⟩) • rawY v ((R.packet k).row j)) i := by
  rw [mulVec_apply_eq_sum,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [Matrix.map_apply,D,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,map_zero,
    zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single k]
  · simp [rawY,Finset.sum_apply,mul_comm]
  · intro h _ hne
    simp [Ne.symm hne]
  · simp

theorem output (v : Raw r b c → ℂ) (q : Fin b × Fin c) (l : R.Src) :
    R.B.map (eval v) q l = R.factor l *
      (valAt (rawY v) (R.key l).1 q.1 * valAt (rawZ v) (R.key l).2 q.2) := by
  have he := congrArg (fun A => A q l) (eval_block R.key v)
  simp only [Matrix.map_apply,block,Matrix.of_apply] at he
  simp only [Matrix.map_apply,B,Matrix.of_apply,map_mul,eval_C,he]
  
theorem mem (v : Raw r b c → ℂ) (w : R.Src → ℂ) (h : (R.D.map (eval v)).mulVec w = 0) :
    (∑ l, w l • R.factor l • box (axis g) (valAt (rawY v) (R.key l).1)
      (valAt (rawZ v) (R.key l).2)) ∈ L.space (rawY v) (rawZ v) := by
  let S := L.space (rawY v) (rawZ v)
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  apply S.add_mem
  · exact S.sum_mem fun l _ => S.smul_mem _ (S.smul_mem _ ((R.allowed l).mem _ _))
  apply S.sum_mem
  intro k _
  exact (R.packet k).mem _ _ (fun j => w (.inr ⟨k,j⟩)) (by
    funext i
    exact (R.equation v w k i).symm.trans (congrFun h (k,i)))

theorem all (v : Raw r b c → ℂ) (h : covers (R.B.map (eval v)) (R.D.map (eval v)))
    (y : Coords b) (z : Coords c) : box (axis g) y z ∈ L.space (rawY v) (rawZ v) := by
  obtain ⟨w,hw,he⟩ := h (fun q => y q.1 * z q.2)
  convert R.mem v w hw using 1
  funext q
  have ht := congrFun he q.2
  change (R.B.map (eval v)).mulVec w q.2 = y q.2.1 * z q.2.2 at ht
  rw [mulVec_apply_eq_sum] at ht
  simp only [box,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← ht,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [R.output]
  ring

end Receiver

/-- Different witnesses (both y and z) for different targets suffice.
In particular this does not assume the common-configuration rank test. -/
theorem grid_of_local_charges (L : Motion a r) (R : ∀ g, Receiver L b c g)
    (h : ∀ g, ∃ v : Raw r b c → ℂ, Function.Surjective ((R g).D.map (eval v)).mulVec ∧
      covers ((R g).B.map (eval v)) ((R g).D.map (eval v))) :
    GridSpan a b c r := by
  obtain ⟨w,_,hw⟩ := common_kernel (fun g => (R g).B) (fun g => (R g).D) h (raw_spark r b c)
  let v : Raw r b c → ℂ := fun l => w l
  exact L.grid (rawY v) (rawZ v) (all_boxes _ fun g => (R g).all v (hw g).2)

#print axioms Charge.mem
#print axioms Receiver.mem
#print axioms grid_of_local_charges
end
end RectangularH3.Centered
