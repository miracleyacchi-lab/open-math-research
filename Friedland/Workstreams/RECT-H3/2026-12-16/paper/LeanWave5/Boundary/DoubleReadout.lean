import FourExtra

/-! Add a single true rank-one radial row that reads independently at two
specified distinguished labels. The displayed vectors are an explicit
eigenbasis: no generic spectrum theorem or extra ambient assumption. -/
namespace RectangularH3.Four
open Model Nodal
noncomputable section

variable {B : Type*} [Fintype B] [DecidableEq B] {n : ℕ}
variable (M : Model B n)

structure TwoReadout where
  p : Off M.g
  q : Off M.g
  hpq : p ≠ q
  u : B → ℂ
  v : B → ℂ
  hu : ∑ j, u j = 0
  hv : ∑ j, v j = 0
  hup : u p.val ≠ 0
  hvq : v q.val ≠ 0
  huq : u q.val = 0
  hvp : v p.val = 0

namespace TwoReadout
variable {M}
variable (D : TwoReadout M)

abbrev AppAx (n : ℕ) := Ax n ⊕ Unit
abbrev AppLabels (M : Model B n) := M.Labels ⊕ Off M.g
abbrev AppForm (B : Type*) (n : ℕ) := B → AppAx n → ℂ

def srcCoeff (j : Off M.g) : ℂ :=
  if j = D.p then D.u j.val else if j = D.q then D.v j.val else 0

def pairX : AppLabels M → AppAx n → ℂ
  | .inl l, .inl i => M.X l i
  | .inl _, .inr _ => 0
  | .inr j, .inl i => D.srcCoeff j * unit (Γ 0) i
  | .inr _, .inr _ => 1

def pairY : AppLabels M → B → ℂ
  | .inl l, j => M.Y l j
  | .inr k, j =>
      if k = D.p then D.u j else if k = D.q then D.v j else unit k.val j - unit M.g j

def base (F : AppForm B n) : Bilin B n := fun j i => F j (.inl i)
def top (F : AppForm B n) (j : B) : ℂ := F j (.inr ())
def read (u : B → ℂ) (F : AppForm B n) : ℂ := ∑ j, u j * R (base F) j

variable {D} {i : B} {F : AppForm B n}
variable (h : Ann (R := AppLabels M) (A := AppAx n) (B := B)
  D.pairX D.pairY (.inl (.inl i)) F)
include h

theorem base_ann : M.MarkAnn i (base F) := by
  obtain ⟨hr,ha,hb⟩ := h
  constructor
  · intro r
    simpa [base,pairX,pairY,Fintype.sum_sum_type] using hr (.inl r)
  · constructor
    · intro a; exact ha (.inl a)
    · intro j
      simpa [base,pairX,pairY,Fintype.sum_sum_type] using hb j

theorem top_mark_zero : top F i = 0 := by
  simpa [pairY,Y,unit,ite_mul,top] using h.2.1 (.inr ())

theorem top_other (j : B) (hp : j ≠ D.p.val) (hq : j ≠ D.q.val) :
    top F j = top F M.g := by
  by_cases hg : j = M.g
  · rw [hg]
  let k : Off M.g := ⟨j,hg⟩
  have hkp : k ≠ D.p := fun he => hp (congrArg Subtype.val he)
  have hkq : k ≠ D.q := fun he => hq (congrArg Subtype.val he)
  have he := h.1 (.inr k)
  apply sub_eq_zero.mp
  simpa [pairX,pairY,base,top,unit,k,srcCoeff,hkp,hkq,Fintype.sum_sum_type,
    sub_mul,ite_mul,Finset.sum_sub_distrib] using he

theorem top_decompose (j : B) : top F j = top F M.g +
    (if j = D.p.val then top F D.p.val-top F M.g else 0) +
    (if j = D.q.val then top F D.q.val-top F M.g else 0) := by
  by_cases hp : j = D.p.val
  · have hq : j ≠ D.q.val := fun hq => D.hpq (Subtype.ext (hp.symm.trans hq))
    simp [hp, show D.p.val ≠ D.q.val from fun eq => D.hpq (Subtype.ext eq)]
  by_cases hq : j = D.q.val
  · simp [hq,show D.q.val ≠ D.p.val from fun eq => D.hpq (Subtype.ext eq.symm)]
  · simpa only [if_neg hp,if_neg hq,add_zero] using top_other h j hp hq

theorem eval_top (w : B → ℂ) (hw : ∑ j, w j = 0) :
    ∑ j, w j * top F j =
      w D.p.val * (top F D.p.val-top F M.g) +
      w D.q.val * (top F D.q.val-top F M.g) := by
  rw [show (∑ j, w j * top F j) =
      ∑ j, ((w j * top F M.g +
      (if j = D.p.val then w j*(top F D.p.val-top F M.g) else 0)) +
      (if j = D.q.val then w j*(top F D.q.val-top F M.g) else 0)) by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [top_decompose h j,mul_add,mul_add,mul_ite,mul_ite,mul_zero],
    Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hw,zero_mul,zero_add]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem eval_pair (k : Off M.g) :
    ∑ j, D.pairY (.inr k) j *
      (D.srcCoeff k * R (base F) j + top F j) = 0 := by
  have hpair (j : B) : ∑ a, D.pairX (.inr k) a * F j a =
      D.srcCoeff k * R (base F) j + top F j := by
    simp [pairX,unit,base,top,Fintype.sum_sum_type,mul_ite]
  simpa only [hpair] using h.1 (.inr k)

theorem top_p : top F D.p.val = top F M.g - read D.u F := by
  have he := eval_pair h D.p
  simp only [pairY,srcCoeff,if_true] at he
  simp_rw [mul_add,Finset.sum_add_distrib] at he
  rw [eval_top h D.u D.hu,D.huq,zero_mul,add_zero] at he
  have hread : ∑ j, D.u j * (D.u D.p.val * R (base F) j) =
      D.u D.p.val * read D.u F := by
    rw [read,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hread,← mul_add] at he
  have hp := (mul_eq_zero.mp he).resolve_left D.hup
  linear_combination hp

theorem top_q : top F D.q.val = top F M.g - read D.v F := by
  have he := eval_pair h D.q
  simp only [pairY,srcCoeff,if_neg D.hpq.symm,if_true] at he
  simp_rw [mul_add,Finset.sum_add_distrib] at he
  rw [eval_top h D.v D.hv,D.hvp,zero_mul,zero_add] at he
  have hread : ∑ j, D.v j * (D.v D.q.val * R (base F) j) =
      D.v D.q.val * read D.v F := by
    rw [read,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hread,← mul_add] at he
  have hq := (mul_eq_zero.mp he).resolve_left D.hvq
  linear_combination hq

theorem top_graph :
    top F M.g = (if i = D.p.val then read D.u F else 0) +
      (if i = D.q.val then read D.v F else 0) := by
  by_cases hp : i = D.p.val
  · have hq : i ≠ D.q.val := fun eq => D.hpq (Subtype.ext (hp.symm.trans eq))
    have he := top_mark_zero h
    rw [hp,top_p h] at he
    simpa only [if_pos hp,if_neg hq,add_zero] using sub_eq_zero.mp he
  by_cases hq : i = D.q.val
  · have he := top_mark_zero h
    rw [hq,top_q h] at he
    simpa only [if_neg hp,if_pos hq,zero_add] using sub_eq_zero.mp he
  · simpa only [if_neg hp,if_neg hq,add_zero] using (top_other h i hp hq).symm.trans
      (top_mark_zero h)

#print axioms top_graph
end TwoReadout
end
end RectangularH3.Four
