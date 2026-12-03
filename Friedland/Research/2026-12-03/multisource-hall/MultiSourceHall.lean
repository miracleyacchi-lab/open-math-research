import Mathlib

/-! UNCOMPILED elementary helpers for the accompanying paper proof.
    Not the official Left to Solve target and not a complete formal proof.
    No assumption of the unproved geometric incidence or generic rank claims. -/
namespace FriedlandMultiSourceHall
open scoped BigOperators

/-- With one spare column, every nonempty Hall neighbourhood has a spare.
    Blocked column sets of distinct owners are disjoint. -/
theorem strict_hall_of_disjoint_forbidden {ι τ κ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq τ] [DecidableEq κ]
    (owner : ι → τ) (P : Finset κ) (blocked : τ → Finset κ)
    (hd : ∀ t u, t ≠ u → Disjoint (blocked t) (blocked u))
    (htotal : Fintype.card ι + 1 ≤ P.card)
    (hcounts : ∀ t, (Finset.univ.filter (fun i => owner i = t)).card + 1 ≤
      (P \ blocked t).card) :
    ∀ S : Finset ι, S.Nonempty →
      S.card + 1 ≤ (S.biUnion (fun i => P \ blocked (owner i))).card := by
  classical
  intro S hS
  obtain ⟨i, hi⟩ := hS
  by_cases hconst : ∀ j ∈ S, owner j = owner i
  · have hs : S ⊆ Finset.univ.filter (fun j => owner j = owner i) := by
      intro j hj
      simp [hconst j hj]
    have hu : (P \ blocked (owner i)) ⊆
        S.biUnion (fun j => P \ blocked (owner j)) := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
    have h1 := Finset.card_le_card hs
    have h2 := Finset.card_le_card hu
    have h3 := hcounts (owner i)
    omega
  · push_neg at hconst
    obtain ⟨j, hj, hneq⟩ := hconst
    have hu : P ⊆ S.biUnion (fun k => P \ blocked (owner k)) := by
      intro x hx
      by_cases hxi : x ∈ blocked (owner i)
      · have hxj : x ∉ blocked (owner j) := by
          intro h
          exact (Finset.disjoint_left.mp (hd (owner i) (owner j) (Ne.symm hneq))) hxi h
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_sdiff.mpr ⟨hx, hxj⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr ⟨hx, hxi⟩⟩
    have hs : S.card ≤ Fintype.card ι := by
      simpa using (Finset.card_le_card (Finset.subset_univ S))
    have h2 := Finset.card_le_card hu
    omega

/-- Algebraic factorization of a split-source row before tau specialization. -/
theorem split_row_factor {R : Type*} [CommRing R] (t A B : R)
    (i j : ℕ) (h : i ≤ j) :
    t^i * A - t^j * B = t^i * (A - t^(j-i) * B) := by
  have hj : i + (j-i) = j := by omega
  rw [mul_sub, ← mul_assoc, ← pow_add, hj]

/-- Once rescaled, the later term vanishes at tau=0. -/
theorem split_row_at_zero {R : Type*} [CommRing R] (A B : R)
    (i j : ℕ) (h : i < j) : A - (0 : R)^(j-i) * B = A := by
  have hz : j-i ≠ 0 := by omega
  rw [zero_pow hz, zero_mul, sub_zero]

/-- Exact pure-donor arithmetic. At least one and at most 12 conditions remain. -/
theorem choose_pure_donors (w : ℕ) (hw : 1 ≤ w) :
    ∃ p e : ℕ, 0 < e ∧ e ≤ 12 ∧ p ≤ w-1 ∧ 9*w-3 = 12*p+e := by
  refine ⟨(9*w-4)/12, (9*w-4)%12+1, ?_⟩
  have hm := Nat.mod_lt (9*w-4) (by decide : 0 < (12 : ℕ))
  have hd := Nat.mod_add_div (9*w-4) 12
  omega

/-- Polynomial budget identities for the unbounded family.
    This only verifies arithmetic; it says nothing about tensor rank by itself. -/
theorem family_identities (q : ℤ) (hq : 0 ≤ q) :
    let a : ℤ := 4*q+13
    let w := 16*q^2+87*q+114
    let b := 9*w-a+2
    let L := 9*q+20
    let c := w*L
    let r := (4*w-1)*L
    let s := a+b-2
    4*w-1 = a*(4*a-17) ∧
    s = 9*w ∧ a*b = (4*w-1)*(L+9) ∧
    r*(s+c) = a*b*c ∧
    (a-3)*(b-3)-(r-3) = 9*w-3 ∧
    (a-4)*(b-4)-(r-4) = 3 ∧
    8*w-2 ≤ b ∧ 3*w+9 ≤ b-5 ∧ 8 ≤ a-2 ∧
    a ≤ b ∧ b ≤ c ∧ c ≤ (a-1)*(b-1) ∧
    3*(w-1) > 12 := by
  dsimp
  have h2 : 0 ≤ q^2 := sq_nonneg q
  have h3 : 0 ≤ q^3 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | ring | nlinarith [hq, h2, h3]

end FriedlandMultiSourceHall
