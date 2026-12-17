import SixOneCycleMatrix133
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-! G49A §1.2 case of two complete bins of width q+1.
The outgoing cut is an explicit tail, and a zero outgoing cut forces
both polynomial vectors to vanish. -/
namespace RectangularH3.FirstAxes.SixOne
open scoped Matrix
open Polynomial Matrix
noncomputable section
variable {F : Type*} [Field F] {ell : ℕ} [NeZero ell]

def splitExp (q : ℕ) (v i : Fin ell) : ℕ :=
  if i.val<ell-v.val then q else q+1

def cutShift (v : Fin ell) (u x : Fin ell → F) (j : Fin ell) : F :=
  u (j-v)*x (j-v)

theorem cutShift_apply_add (v : Fin ell) (u x : Fin ell → F) (i : Fin ell) :
    cutShift v u x (i+v)=u i*x i := by simp [cutShift]

theorem cutShift_injective (v : Fin ell) (u : Fin ell → F) (hu : ∀ i,u i≠0) :
    Function.Injective (cutShift v u) := by
  intro x y h
  funext i
  have hh := congrFun h (i+v)
  rw [cutShift_apply_add,cutShift_apply_add] at hh
  exact mul_left_cancel₀ (hu i) hh

def lowerTail {n : ℕ} (l : ℕ) (x : Fin n → F) : Prop :=
  ∀ i, i.val<l → x i=0

theorem shifted_lower_tail (v : Fin ell) (u x : Fin ell → F) {l : ℕ}
    (hl : lowerTail l x) (hh : ∀ i : Fin ell, ell-v.val≤i.val → x i=0) :
    lowerTail (l+v.val) (cutShift v u x) := by
  intro j hj
  let i := j-v
  have he : i+v=j := sub_add_cancel j v
  rw [← he,cutShift_apply_add]
  by_cases hi : ell-v.val≤i.val
  · rw [hh i hi,mul_zero]
  · have hi' : i.val+v.val<ell := by omega
    have hj' : j.val=i.val+v.val := by
      rw [← he,Fin.val_add, Nat.mod_eq_of_lt hi']
    rw [hl i (by omega),mul_zero]

theorem short_bin_exact_boundary
    (v : Fin ell) (u : Fin ell → F) (hu : ∀ j,u j≠0) {q : ℕ} (hq : 0<q)
    (g : Fin ell → Polynomial F)
    (hwidth : ∀ j, ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g j).natDegree<q+1) :
    let f := (binH (Equiv.addRight v) u (splitExp q v)).mulVec g
    let c (j : Fin ell) := (f j).coeff 0
    let d (j : Fin ell) := (f j).coeff q
    (∀ i, g i=C (c i)) ∧ (∀ i, ell-v.val≤i.val → c i=0) ∧ d=cutShift v u c := by
  dsimp only
  let H := binH (Equiv.addRight v) u (splitExp q v)
  let f := H.mulVec g
  have hep (i : Fin ell) : 0<splitExp q v i := by
    simp only [splitExp]
    split <;> omega
  have he := binH_degree (Equiv.addRight v) u (splitExp q v) hu hep g
      (show 0<q+1 by omega) hwidth
  have hgconst (i : Fin ell) : g i=C ((g i).coeff 0) := by
    rcases he i with hi|hi
    · simp [hi]
    · apply eq_C_of_natDegree_le_zero
      have hh : q≤splitExp q v i := by unfold splitExp; split <;> omega
      omega
  have hgzero (i : Fin ell) (hi : ell-v.val≤i.val) : g i=0 := by
    rcases he i with hz|hz
    · exact hz
    · simp only [splitExp,if_neg (not_lt.mpr hi)] at hz
      omega
  have hfstep (i : Fin ell) :
      f (i+v) = g (i+v) + C (u i)*X^(splitExp q v i)*g i :=
    binH_apply (Equiv.addRight v) u (splitExp q v) g i
  have hc (j : Fin ell) : (f j).coeff 0=(g j).coeff 0 := by
    let i := j-v
    have h := congrArg (fun p : Polynomial F => p.coeff 0) (hfstep i)
    have heq : i+v=j := sub_add_cancel j v
    rw [heq, coeff_add, hgconst i] at h
    have hp : splitExp q v i ≠ 0 := (hep i).ne'
    simpa [mul_comm (X^(splitExp q v i)), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,Ne.symm hp] using h
  refine ⟨fun i => (hgconst i).trans (congrArg C (hc i).symm), fun i hi => ?_, ?_⟩
  · rw [hc,hgzero i hi,coeff_zero]
  · funext j
    let i := j-v
    have h := congrArg (fun p : Polynomial F => p.coeff q) (hfstep i)
    have heq : i+v=j := sub_add_cancel j v
    rw [heq,coeff_add,hgconst j,hgconst i] at h
    change (f j).coeff q = u i*(f i).coeff 0
    rw [hc]
    by_cases hi : i.val<ell-v.val
    · simpa [coeff_C,hq.ne',splitExp,hi,mul_comm (X^q), ← mul_assoc, ← map_mul, coeff_C_mul_X_pow] using h
    · have hz : (g i).coeff 0=0 := by rw [hgzero i (Nat.le_of_not_gt hi),coeff_zero]
      rw [hz,mul_zero]
      simpa [coeff_C,hq.ne',hz] using h

/-- Two consecutive short bins have the exact remaining-tail support.
Both equations are actual polynomials under the same matrix H, with
their shared boundary coefficient identified. -/
theorem two_short_bins_tail
    (v : Fin ell) (u : Fin ell → F) (hu : ∀ j,u j≠0) {q : ℕ} (hq : 0<q)
    (g₁ g₂ : Fin ell → Polynomial F)
    (h₁ : ∀ j, ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g₁ j).natDegree<q+1)
    (h₂ : ∀ j, ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g₂ j).natDegree<q+1)
    (hl : ∀ j, ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g₁ j).coeff q =
      ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g₂ j).coeff 0) :
    let out (j : Fin ell) := ((binH (Equiv.addRight v) u (splitExp q v)).mulVec g₂ j).coeff q
    lowerTail (v.val+v.val) out ∧ (out=0 → g₁=0 ∧ g₂=0) := by
  dsimp only
  let H := binH (Equiv.addRight v) u (splitExp q v)
  let c₁ (j : Fin ell) := (H.mulVec g₁ j).coeff 0
  let c₂ (j : Fin ell) := (H.mulVec g₂ j).coeff 0
  let d₂ (j : Fin ell) := (H.mulVec g₂ j).coeff q
  obtain ⟨hg₁,hhi₁,hd₁⟩ := short_bin_exact_boundary v u hu hq g₁ h₁
  obtain ⟨hg₂,hhi₂,hd₂⟩ := short_bin_exact_boundary v u hu hq g₂ h₂
  change d₂=cutShift v u c₂ at hd₂
  have hmid : c₂=cutShift v u c₁ := (funext hl).symm.trans hd₁
  constructor
  · change lowerTail (v.val+v.val) d₂
    rw [hd₂]
    apply shifted_lower_tail v u c₂ _ hhi₂
    rw [hmid]
    have h := shifted_lower_tail v u c₁ (l := 0) (by intro i hi; omega) hhi₁
    simpa using h
  · change d₂=0 → g₁=0 ∧ g₂=0
    intro hzero
    have hshift0 : cutShift v u (0 : Fin ell → F)=0 := by
      funext i
      simp [cutShift]
    have hc₂ := cutShift_injective v u hu (hd₂.symm.trans (hzero.trans hshift0.symm))
    have hc₁ := cutShift_injective v u hu (hmid.symm.trans (hc₂.trans hshift0.symm))
    have hz (g : Fin ell → Polynomial F) (c : Fin ell → F)
      (hg : ∀ i, g i=C (c i)) (hc : c=0) : g=0 := by
      rw [hc] at hg
      funext i
      simpa using hg i
    exact ⟨hz _ _ hg₁ hc₁,hz _ _ hg₂ hc₂⟩

#print axioms short_bin_exact_boundary
#print axioms two_short_bins_tail
end
end RectangularH3.FirstAxes.SixOne
