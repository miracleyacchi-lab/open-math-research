import SixOnePivotChart140
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace RectangularH3.FirstAxes.SixOne
open Matrix Function
open scoped BigOperators
noncomputable section

private def physicalLineRows {J : Type*} {n : ℕ}
    (u : Fin (n+1) → ℂ) (A : J → Fin (n+1) → ℂ) :=
  (Matrix.of fun r j => linePivot u (A j) r : Matrix (Fin n) J ℂ)

private theorem physicalLineRows_head {J : Type*} [Fintype J] {n : ℕ}
    (hn : 2 ≤ n) (u : Fin (n+1) → ℂ) (A : J → Fin (n+1) → ℂ)
    (h : Surjective (physicalLineRows u A).mulVec) : u 0 ≠ 0 := by
  intro hz
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a ≠ b := by intro e; have hh := congrArg Fin.val e; simp [a,b] at hh
  have hrow (w : J → ℂ) (r : Fin n) :
      (physicalLineRows u A).mulVec w r = (-u r.succ) * ∑ j, A j 0 * w j := by
    simp only [physicalLineRows,Matrix.mulVec,dotProduct,Matrix.of_apply,linePivot,hz,
      zero_mul,zero_sub,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  by_cases ha : u a.succ=0
  · obtain ⟨w,hw⟩ := h (fun _ => 1)
    have ha' := (hrow w a).symm.trans (congrFun hw a)
    simp [ha] at ha'
  · obtain ⟨w,hw⟩ := h (fun r => if r=b then 1 else 0)
    have hw₀ := (hrow w a).symm.trans (congrFun hw a)
    have hsum : (∑ j, A j 0 * w j)=0 := by
      simp only [if_neg hab] at hw₀
      exact (mul_eq_zero.mp hw₀).resolve_left (neg_ne_zero.mpr ha)
    have hw₁ := (hrow w b).symm.trans (congrFun hw b)
    simp [hsum] at hw₁

/-- The literal pivot rows are the two projections modulo their owner lines. -/
theorem actualLineRows_output {J : Type*} [Fintype J] {n m : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m)
    (u : Fin (n+1) → ℂ) (v : Fin (m+1) → ℂ)
    (A : J → Fin (n+1) → ℂ) (B : J → Fin (m+1) → ℂ)
    (h : Surjective (Matrix.of (fun (r : Fin n ⊕ Fin m) j =>
      r.elim (fun a => linePivot u (A j) a) (fun b => linePivot v (B j) b))).mulVec) :
    (∀ (a : Fin (n+1) → ℂ) (b : Fin (m+1) → ℂ), ∃ (w : J → ℂ) (α β : ℂ),
      (∀ r, α*u r+∑ j,A j r*w j=a r) ∧ (∀ r, β*v r+∑ j,B j r*w j=b r)) ∧
      ∀ (w : J → ℂ), (Matrix.of (fun (r : Fin n ⊕ Fin m) j =>
        r.elim (fun a => linePivot u (A j) a) (fun b => linePivot v (B j) b))).mulVec w=0 →
      (∃ α : ℂ, ∀ r, ∑ j,A j r*w j=α*u r) ∧
      (∃ β : ℂ, ∀ r, ∑ j,B j r*w j=β*v r) := by
  let M := Matrix.of (fun (r : Fin n ⊕ Fin m) j =>
    r.elim (fun a => linePivot u (A j) a) (fun b => linePivot v (B j) b))
  have hA : Surjective (physicalLineRows u A).mulVec := by
    intro y
    obtain ⟨w,hw⟩ := h (Sum.elim y (fun _ => 0))
    exact ⟨w,funext fun r => congrFun hw (Sum.inl r)⟩
  have hB : Surjective (physicalLineRows v B).mulVec := by
    intro y
    obtain ⟨w,hw⟩ := h (Sum.elim (fun _ => 0) y)
    exact ⟨w,funext fun r => congrFun hw (Sum.inr r)⟩
  have hu := physicalLineRows_head hn u A hA
  have hv := physicalLineRows_head hm v B hB
  let f (w : J → ℂ) (r : Fin (n+1)) := ∑ j,A j r*w j
  let g (w : J → ℂ) (r : Fin (m+1)) := ∑ j,B j r*w j
  have hl (w : J → ℂ) (r : Fin n) : linePivot u (f w) r = M.mulVec w (Sum.inl r) := by
    simp only [f,M,linePivot,Matrix.mulVec,dotProduct,Matrix.of_apply,Sum.elim_inl,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hr (w : J → ℂ) (r : Fin m) : linePivot v (g w) r = M.mulVec w (Sum.inr r) := by
    simp only [g,M,linePivot,Matrix.mulVec,dotProduct,Matrix.of_apply,Sum.elim_inr,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  constructor
  · intro a b
    obtain ⟨w,hw⟩ := h (Sum.elim (linePivot u a) (linePivot v b))
    have ha (r : Fin n) : linePivot u (a-f w) r=0 := by
      have h₀ := (hl w r).trans (congrFun hw (Sum.inl r))
      change linePivot u (f w) r = linePivot u a r at h₀
      simp only [linePivot,Pi.sub_apply] at h₀ ⊢
      linear_combination -h₀
    have hb (r : Fin m) : linePivot v (b-g w) r=0 := by
      have h₀ := (hr w r).trans (congrFun hw (Sum.inr r))
      change linePivot v (g w) r = linePivot v b r at h₀
      simp only [linePivot,Pi.sub_apply] at h₀ ⊢
      linear_combination -h₀
    obtain ⟨α,hα⟩ := (linePivot_zero_iff u _ hu).mp ha
    obtain ⟨β,hβ⟩ := (linePivot_zero_iff v _ hv).mp hb
    refine ⟨w,α,β,fun r => ?_,fun r => ?_⟩
    · have h₀ : a r-f w r = α*u r := congrFun hα r
      change α*u r+f w r=a r
      linear_combination -h₀
    · have h₀ : b r-g w r = β*v r := congrFun hβ r
      change β*v r+g w r=b r
      linear_combination -h₀
  · intro w hw
    have ha (r : Fin n) : linePivot u (f w) r=0 := (hl w r).trans (congrFun hw (Sum.inl r))
    have hb (r : Fin m) : linePivot v (g w) r=0 := (hr w r).trans (congrFun hw (Sum.inr r))
    obtain ⟨α,hα⟩ := (linePivot_zero_iff u _ hu).mp ha
    obtain ⟨β,hβ⟩ := (linePivot_zero_iff v _ hv).mp hb
    exact ⟨⟨α,fun r=>congrFun hα r⟩,⟨β,fun r=>congrFun hβ r⟩⟩
end
end RectangularH3.FirstAxes.SixOne
