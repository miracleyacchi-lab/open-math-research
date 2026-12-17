import CenteredJoint116

/-! Concrete single-scale realization of every order comparison in
SPLIT_LADDER §2 for one CENTERED packet per donor. Label numbering
within a donor is in core order and tail order; no consecutive IDs
between separate donors are needed. -/
namespace RectangularH3.Centered
open Packet
noncomputable section
variable {a r : ℕ}

structure Scheme (a r : ℕ) where
  owner : Fin r → Fin a
  successor : Fin r → Fin a
  color : Fin r → Fin a
  tail : Fin r → Bool

namespace Scheme
variable (S : Scheme a r)

def slope (i : Fin r) := if S.tail i then 3*r+1+i.val else i.val
def speed (i : Fin r) := if S.tail i then i.val else r+1+i.val

theorem slope_inj : Function.Injective S.slope := by
  intro i j h
  unfold slope at h
  split at h <;> split at h <;> omega

theorem speed_inj : Function.Injective S.speed := by
  intro i j h
  unfold speed at h
  split at h <;> split at h <;> omega

def motion : Motion a r :=
  ⟨axis ∘ S.owner,axis ∘ S.successor,axis ∘ S.color,S.slope,S.speed,S.slope_inj,S.speed_inj⟩

theorem core_pair {i j : Fin r} (hi : S.tail i = false) (hj : S.tail j = false)
    (ne : i ≠ j) :
    S.motion.cost i j = r+1+i.val+j.val ∧
    S.motion.lead i j = axis (S.color (min i j)) := by
  simp only [Motion.cost,Motion.lead,motion,price,signedLead,speed,slope,hi,hj,
    Bool.false_eq_true,if_false,Function.comp_apply]
  rcases lt_or_gt_of_ne ne with h | h
  · rw [min_eq_left h.le,if_neg (by omega),if_neg (by omega),neg_smul,one_smul,neg_neg]
    exact ⟨by omega,rfl⟩
  rw [min_eq_right h.le,if_pos (by omega),if_pos (by omega),one_smul]
  exact ⟨by omega,rfl⟩

theorem tail_pair {i j : Fin r} (hi : S.tail i = true) (hj : S.tail j = true)
    (ne : i ≠ j) :
    S.motion.cost i j = 3*r+1+i.val+j.val ∧
    S.motion.lead i j = axis (S.color (min i j)) := by
  simp only [Motion.cost,Motion.lead,motion,price,signedLead,speed,slope,hi,hj,
    if_true,Function.comp_apply]
  rcases lt_or_gt_of_ne ne with h | h
  · rw [min_eq_left h.le,if_neg (by omega),if_neg (by omega),neg_smul,one_smul,neg_neg]
    exact ⟨by omega,rfl⟩
  rw [min_eq_right h.le,if_pos (by omega),if_pos (by omega),one_smul]
  exact ⟨by omega,rfl⟩

theorem core_tail {i j : Fin r} (hi : S.tail i = false) (hj : S.tail j = true) :
    S.motion.cost i j = 3*r+1+2*j.val ∧
    S.motion.lead i j = -axis (S.color j) := by
  simp only [Motion.cost,Motion.lead,motion,price,signedLead,speed,slope,hi,hj,
    Bool.false_eq_true,if_false,if_true,Function.comp_apply]
  rw [if_neg (by omega),if_pos (by omega),neg_smul,one_smul]
  exact ⟨by omega,rfl⟩

theorem tail_core {i j : Fin r} (hi : S.tail i = true) (hj : S.tail j = false) :
    S.motion.cost i j = 3*r+1+2*i.val ∧
    S.motion.lead i j = -axis (S.color i) := by
  simp only [Motion.cost,Motion.lead,motion,price,signedLead,speed,slope,hi,hj,
    Bool.false_eq_true,if_false,if_true,Function.comp_apply]
  rw [if_pos (by omega),if_neg (by omega),one_smul]
  exact ⟨by omega,rfl⟩

/-- Pure token: any core/core pair, or an earlier tail at a tail.
Every later eligible index is more expensive (including all tails
at any core evaluation). A self coordinate carries no drift. -/
theorem later_core {i j l : Fin r} (hi : S.tail i = false) (hj : S.tail j = false)
    (ne : i ≠ j) (hl : l ≠ i) (order : S.tail l = false → j < l) :
    S.motion.cost i j < S.motion.cost i l := by
  rw [(S.core_pair hi hj ne).1]
  cases h : S.tail l with
  | false => rw [(S.core_pair hi h hl.symm).1]; have := order h; omega
  | true => rw [(S.core_tail hi h).1]; omega

theorem later_tail {i j l : Fin r} (hi : S.tail i = true) (hj : S.tail j = true)
    (hji : j < i) (hl : l ≠ i) (order : S.tail l = true → j < l) :
    S.motion.cost i j < S.motion.cost i l := by
  rw [(S.tail_pair hi hj hji.ne.symm).1]
  cases h : S.tail l with
  | false => rw [(S.tail_core hi h).1]; omega
  | true => rw [(S.tail_pair hi h hl.symm).1]; have := order h; omega

/-- Exactly the signed tied core list at a tail evaluation. -/
theorem mixture {i j : Fin r} (hi : S.tail i = true)
    (keep : S.tail j = true → i ≤ j) :
    (j ≠ i → 3*r+1+2*i.val ≤ S.motion.cost i j) ∧
    S.motion.active i j (3*r+1+2*i.val) =
      (if S.tail j then (0 : ℂ) else -1) • axis (S.color i) := by
  cases h : S.tail j with
  | false =>
    have ne : j ≠ i := fun hji => by rw [hji,hi] at h; contradiction
    obtain ⟨eq,ld⟩ := S.tail_core hi h
    simp [Motion.active,ne,eq,ld]
  | true =>
    rcases (keep h).eq_or_lt with eq | lt
    · subst j; simp [Motion.active]
    have late : 3*r+1+2*i.val < S.motion.cost i j := by
      rw [(S.tail_pair hi h lt.ne).1]; omega
    simp [Motion.active,late.ne.symm,late.le]

#print axioms later_core
#print axioms later_tail
#print axioms mixture
end Scheme
end
end RectangularH3.Centered
