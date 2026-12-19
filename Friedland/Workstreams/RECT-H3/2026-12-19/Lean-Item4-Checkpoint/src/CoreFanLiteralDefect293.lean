import Target
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Start from the negation of the exact complex tangent witness, with the
marks fixed before the test tensor. Choose a genuine maximal-rank literal
Jacobian and, over that rank stratum, a conormal of maximal slice rank. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module
noncomputable section

abbrev Fiber293 (a b c : ℕ) := (Fin a × Fin b) × Fin c
abbrev Arm293 (a b c r : ℕ) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))

structure Mark293 (a b c r : ℕ) where
  x : Fin r → Fin a → ℂ
  y : Fin r → Fin b → ℂ
  z : Fin r → Fin c → ℂ

def literalJac293 {a b c r : ℕ} (m : Mark293 a b c r) :
    Matrix (Arm293 a b c r) (Fiber293 a b c) ℂ :=
  Matrix.of fun p q =>
    match p.2 with
    | .inl i => if i=q.1.1 then m.y p.1 q.1.2 * m.z p.1 q.2 else 0
    | .inr (.inl j) => if j=q.1.2 then m.x p.1 q.1.1 * m.z p.1 q.2 else 0
    | .inr (.inr k) => if k=q.2 then m.x p.1 q.1.1 * m.y p.1 q.1.2 else 0

def slices293 {a b c : ℕ} (f : Fiber293 a b c → ℂ) :
    Matrix (Fin a × Fin b) (Fin c) ℂ := Matrix.of fun p j => f (p,j)

theorem literalJac_apply293 {a b c r : ℕ} (m : Mark293 a b c r)
    (u : Arm293 a b c r → ℂ) (q : Fiber293 a b c) :
    ((literalJac293 m).transpose *ᵥ u) q =
      ∑ i, (u (i,.inl q.1.1) * (m.y i q.1.2 * m.z i q.2) +
          m.x i q.1.1 * (u (i,.inr (.inl q.1.2)) * m.z i q.2) +
          m.x i q.1.1 * (m.y i q.1.2 * u (i,.inr (.inr q.2)))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
    literalJac293, Matrix.of_apply, Fintype.sum_sum_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem literal_span_iff293 {a b c r : ℕ} :
    ComplexSpan a b c r ↔ ∃ m : Mark293 a b c r,
      (literalJac293 m).rank = Fintype.card (Fiber293 a b c) := by
  classical
  have hSurj (m : Mark293 a b c r) :
      Function.Surjective (literalJac293 m).transpose.mulVecLin ↔
        (literalJac293 m).rank = Fintype.card (Fiber293 a b c) := by
    rw [← Matrix.rank_transpose, Matrix.rank, ← LinearMap.range_eq_top]
    constructor
    · intro h
      rw [h, finrank_top, Module.finrank_fintype_fun_eq_card]
    · intro h
      apply Submodule.eq_top_of_finrank_eq
      simpa only [Module.finrank_fintype_fun_eq_card] using h
  constructor
  · rintro ⟨x,y,z,h⟩
    refine ⟨⟨x,y,z⟩, (hSurj _).mp ?_⟩
    intro t
    obtain ⟨u,v,w,ht⟩ := h (fun i j k => t ((i,j),k))
    let all : Arm293 a b c r → ℂ := fun p =>
      match p.2 with
      | .inl i => u p.1 i
      | .inr (.inl j) => v p.1 j
      | .inr (.inr k) => w p.1 k
    refine ⟨all, funext fun q => ?_⟩
    change ((literalJac293 ⟨x,y,z⟩).transpose *ᵥ all) q = t q
    rw [literalJac_apply293]
    exact (ht q.1.1 q.1.2 q.2).symm
  · rintro ⟨m,hm⟩
    refine ⟨m.x, m.y, m.z, fun t => ?_⟩
    obtain ⟨u, hu⟩ := (hSurj m).mpr hm (fun q => t q.1.1 q.1.2 q.2)
    refine ⟨fun i j => u (i,.inl j), fun i j => u (i,.inr (.inl j)),
      fun i j => u (i,.inr (.inr j)), fun i j k => ?_⟩
    have hp := congrFun hu ((i,j),k)
    change ((literalJac293 m).transpose *ᵥ u) ((i,j),k) = t i j k at hp
    rw [literalJac_apply293] at hp
    exact hp.symm

theorem literal_max_defect293 {a b c r : ℕ} (h : ¬ ComplexSpan a b c r) :
    ∃ (m : Mark293 a b c r) (f : Fiber293 a b c → ℂ),
      0 < finrank ℂ (LinearMap.ker (literalJac293 m).mulVecLin) ∧
      f ≠ 0 ∧ (literalJac293 m) *ᵥ f = 0 ∧
      (∀ n : Mark293 a b c r, (literalJac293 n).rank ≤ (literalJac293 m).rank) ∧
      ∀ (n : Mark293 a b c r) (g : Fiber293 a b c → ℂ),
        (literalJac293 n).rank = (literalJac293 m).rank →
        (literalJac293 n) *ᵥ g = 0 → (slices293 g).rank ≤ (slices293 f).rank := by
  classical
  let bnd := Fintype.card (Fiber293 a b c)
  let R := fun n : ℕ => ∃ m : Mark293 a b c r, (literalJac293 m).rank = n
  let m0 : Mark293 a b c r := ⟨0,0,0⟩
  let d := Nat.findGreatest R bnd
  obtain ⟨m₁,hm₁⟩ : R d := Nat.findGreatest_spec (Matrix.rank_le_card_width (literalJac293 m0)) ⟨m0,rfl⟩
  have hR (n : Mark293 a b c r) : (literalJac293 n).rank ≤ d :=
    Nat.le_findGreatest (Matrix.rank_le_card_width (literalJac293 n)) ⟨n,rfl⟩
  have hd : d < bnd := by
    apply lt_of_le_of_ne (Nat.findGreatest_le _)
    intro he
    exact h (literal_span_iff293.mpr ⟨m₁, hm₁.trans he⟩)
  have hdim {m : Mark293 a b c r} (hm : (literalJac293 m).rank = d) :
      0 < finrank ℂ (LinearMap.ker (literalJac293 m).mulVecLin) := by
    have hr := (literalJac293 m).mulVecLin.finrank_range_add_finrank_ker
    change (literalJac293 m).rank + _ = _ at hr
    rw [hm, Module.finrank_fintype_fun_eq_card] at hr
    omega
  have hex {m : Mark293 a b c r} (hm : (literalJac293 m).rank = d) :
      ∃ f : Fiber293 a b c → ℂ, f ≠ 0 ∧ (literalJac293 m) *ᵥ f = 0 := by
    have hn : LinearMap.ker (literalJac293 m).mulVecLin ≠ ⊥ :=
      fun hb => by
        have hd' := hdim hm
        rw [hb, finrank_bot] at hd'
        omega
    obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact ⟨f,hf0,hf⟩
  let P := fun p : ℕ => ∃ (m : Mark293 a b c r) (f : Fiber293 a b c → ℂ),
    (literalJac293 m).rank = d ∧ f ≠ 0 ∧ (literalJac293 m) *ᵥ f = 0 ∧ (slices293 f).rank = p
  obtain ⟨f₁,hf₁,hkf₁⟩ := hex hm₁
  let best := Nat.findGreatest P (Fintype.card (Fin c))
  obtain ⟨m,f,hm,hf,hkf,hfbest⟩ : P best :=
    Nat.findGreatest_spec (Matrix.rank_le_card_width (slices293 f₁)) ⟨m₁,f₁,hm₁,hf₁,hkf₁,rfl⟩
  refine ⟨m,f,hdim hm,hf,hkf,fun n => hm ▸ hR n,fun n g hn hg => ?_⟩
  by_cases hg0 : g = 0
  · subst g
    have hz : slices293 (0 : Fiber293 a b c → ℂ) = 0 := rfl
    simp [hz]
  · rw [hfbest]
    exact Nat.le_findGreatest (Matrix.rank_le_card_width (slices293 g))
      ⟨n,g,hn.trans hm,hg0,hg,rfl⟩

#print axioms literal_span_iff293
#print axioms literal_max_defect293
end
end RectangularH3.FortyEight.SmallWide
