import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1
import Mathlib

/- A bounded witness is reselected only after projecting from an endpoint
of a constant-rank interval. H1 stops at a hole in the active child too.
The other three branches have a ≥ 13, so none of the exclusions apply. -/
open scoped Nat BigOperators

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    a ≤ 12 →
    (a,c) ≠ (4,b+1) → (a,c) ≠ (5,b+1) →
    (∀ k : ℕ, (a,b,c) ≠ (4,2*k,2*k+2)) →
    (∀ k : ℕ, (a,b,c) ≠ (6,2*k,2*k+4)) →
    (c+1 < (a-1)*(b-1) →
      ((a,c+1) ≠ (4,b+1) ∧ (a,c+1) ≠ (5,b+1) ∧
      (∀ k : ℕ, (a,b,c+1) ≠ (4,2*k,2*k+2)) ∧
      (∀ k : ℕ, (a,b,c+1) ≠ (6,2*k,2*k+4))) →
      a*b*(c+1) ⌈/⌉ (a+b+(c+1)-2) ≠ r) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
    ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
        x t i*(v t j*z t k) + x t i*(y t j*w t k))

def H2 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    13 ≤ a → (c ≤ a + b - 2 + 4 ∨ a*b-r ≤ 3*b) →
    (c+1 < (a-1)*(b-1) → a*b*(c+1) ⌈/⌉ (a+b+(c+1)-2) ≠ r) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
    ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
        x t i*(v t j*z t k) + x t i*(y t j*w t k))

def H3 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    13 ≤ a → a ≤ 47 → a+b-2+5 ≤ c → 3*b < a*b-r →
    (c+1 < (a-1)*(b-1) → a*b*(c+1) ⌈/⌉ (a+b+(c+1)-2) ≠ r) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
    ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
        x t i*(v t j*z t k) + x t i*(y t j*w t k))

def H4 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    48 ≤ a → a+b-2+5 ≤ c → 3*b < a*b-r →
    (c+1 < (a-1)*(b-1) → a*b*(c+1) ⌈/⌉ (a+b+(c+1)-2) ≠ r) →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
    ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
        x t i*(v t j*z t k) + x t i*(y t j*w t k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro h₁ h₂ h₃ h₄ a b z ha hab hbz hzu h4 h5 h42 h64
  let U := (a-1)*(b-1)
  let R := fun c : ℕ => a*b*c ⌈/⌉ (a+b+c-2)
  let good := fun c : ℕ => (a,c) ≠ (4,b+1) ∧ (a,c) ≠ (5,b+1) ∧
    (∀ k : ℕ, (a,b,c) ≠ (4,2*k,2*k+2)) ∧ (∀ k : ℕ, (a,b,c) ≠ (6,2*k,2*k+4))
  have reach : ∀ n c : ℕ, b < c → c < U → good c → U ≤ c+n →
      ∃ d, c ≤ d ∧ b < d ∧ d < U ∧ good d ∧ R d = R c ∧
        (d+1 < U → good (d+1) → R (d+1) ≠ R d) := by
    intro n
    induction n with
    | zero => intro c _ hc _ h; omega
    | succ n ih =>
      intro c hbc hc hg hn
      by_cases h : c+1 < U ∧ good (c+1) ∧ R (c+1) = R c
      · obtain ⟨hcu,hgc,hec⟩ := h
        obtain ⟨d,hcd,hbd,hd,hgd,hed,ht⟩ := ih (c+1) (by omega) hcu hgc (by omega)
        exact ⟨d,by omega,hbd,hd,hgd,hed.trans hec,ht⟩
      · exact ⟨c,le_rfl,hbc,hc,hg,rfl,fun hcu hgc he => h ⟨hcu,hgc,he⟩⟩
  obtain ⟨d,hzd,hbd,hd,hgd,hed,ht⟩ :=
    reach U z hbz hzu ⟨h4,h5,h42,h64⟩ (by omega)
  have span :
      ∃ x : Fin (R d) → Fin a → ℂ, ∃ y : Fin (R d) → Fin b → ℂ,
      ∃ z' : Fin (R d) → Fin d → ℂ,
      ∀ T : Fin a → Fin b → Fin d → ℂ, ∃ u : Fin (R d) → Fin a → ℂ,
      ∃ v : Fin (R d) → Fin b → ℂ, ∃ w : Fin (R d) → Fin d → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z' t k) +
          x t i*(v t j*z' t k) + x t i*(y t j*w t k)) := by
    by_cases low : a ≤ 12
    · exact h₁ a b d ha hab hbd hd low hgd.1 hgd.2.1 hgd.2.2.1 hgd.2.2.2 ht
    have high : 13 ≤ a := by omega
    have free : good (d+1) := by
      refine ⟨?_,?_,?_,?_⟩
      · intro e; have hh : a = 4 := congrArg Prod.fst e; omega
      · intro e; have hh : a = 5 := congrArg Prod.fst e; omega
      · intro k e; have hh : a = 4 := congrArg Prod.fst e; omega
      · intro k e; have hh : a = 6 := congrArg Prod.fst e; omega
    have cap : d+1 < U → R (d+1) ≠ R d := fun e => ht e free
    by_cases easy : d ≤ a+b-2+4 ∨ a*b-R d ≤ 3*b
    · exact h₂ a b d ha hab hbd hd high easy cap
    have late : a+b-2+5 ≤ d := by omega
    have cost : 3*b < a*b-R d := by omega
    by_cases mid : a ≤ 47
    · exact h₃ a b d ha hab hbd hd high mid late cost cap
    exact h₄ a b d ha hab hbd hd (by omega) late cost cap
  apply CriticalReduction.bounded_of_witness
  rw [hed] at span
  obtain ⟨x,y,z',hspan⟩ := span
  let emb : Fin z → Fin d := Fin.castLE hzd
  refine ⟨x,y,fun t k => z' t (emb k),?_⟩
  intro T
  let ext : Fin a → Fin b → Fin d → ℂ :=
    fun i j k => if e : k.val < z then T i j ⟨k.val,e⟩ else 0
  obtain ⟨u,v,w,hw⟩ := hspan ext
  refine ⟨u,v,fun t k => w t (emb k),?_⟩
  intro i j k
  simpa [ext,emb,k.isLt] using hw i j (emb k)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R1
