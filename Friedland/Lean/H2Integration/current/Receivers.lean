import Widths
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! Parts of e1-symbolic-receivers/PROOF.md, Dec 14 2026.
The full local rank hypothesis and geometric gluing remain separate. -/

section
namespace ResearchVerification.Friedland.SquareH2.Additional
open scoped Nat
set_option maxHeartbeats 1000000

/-- Dimension test for the three-label construction, independent of its
geometric injectivity step. The subtraction in 4*k-a is avoided. -/
theorem head_cost (h q k : ℕ) (hh : 1 ≤ h) :
    let a := 2*h+1
    let m := h+2*q
    let d := a+m+m-2
    critical a m ≤ a*q+k ↔ a*(a-2)^2+a*d ≤ 4*k*d := by
  intro a m d
  have ha : a-2+2=a := by omega
  have hd : d=a-2+2*m := by omega
  have hid : 4*(a*m*m)=a*(a-2)^2+a*d+4*(a*q*d) := by
    have hx : a-2+1=2*h := by omega
    have hm : 2*m=a-2+1+4*q := by omega
    rw [hd]
    calc
      _ = a*(2*m)*(2*m) := by ring
      _ = _ := by rw [hm];ring
  have he : 4*(d*(a*q+k))=4*k*d+4*(a*q*d) := by ring
  unfold critical
  rw [ceilDiv_le_iff_le_mul (by omega : 0<a+m+m-2)]
  change a*m*m ≤ d*(a*q+k) ↔ _
  omega

theorem head_parameters (h q : ℕ) (hh : 3 ≤ h) :
    let a := 2*h+1
    let m := h+2*q
    let d := a+m+m-2
    let r := critical a m
    let k := r-a*q
    a*(a-2)^2+a*d ≤ 4*(a/3)*d ↔
      r=a*q+k ∧ a<4*k ∧ k ≤ a/3 ∧ 4*k-a ≤ k ∧ k ≤ h-1 ∧
      a*h*h ≤ k*(a+h+h-2)+q*(4*k-a) := by
  intro a m d r k
  have hc : 0<d := by omega
  have hr : a*m*m ≤ d*r := (ceilDiv_le_iff_le_mul hc).mp (le_refl r)
  have he (l : ℕ) : r ≤ a*q+l ↔ a*(a-2)^2+a*d ≤ 4*l*d := head_cost h q l (by omega)
  have hl : a*q<r := by
    by_contra! H
    have hm := (he 0).mp (by omega)
    have hp := Nat.mul_pos (by omega : 0<a) hc
    rw [mul_zero,zero_mul] at hm
    omega
  have h₁ : r=a*q+k := by omega
  have hk : a<4*k := by
    have ht := (he k).mp h₁.le
    have hp : 0<a*(a-2)^2 := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    by_contra! hn
    have hu := Nat.mul_le_mul_right d hn
    omega
  have h₂ : d=a+h+h-2+4*q := by omega
  have h₃ : a+h+h-2+1=4*h := by omega
  have h₄ : 4*k-a+a=4*k := by omega
  have balance : d*r+a*h*h = a*m*m+(k*(a+h+h-2)+q*(4*k-a)) := by
    rw [h₂,h₁]
    change _ = a*(h+2*q)*(h+2*q)+_
    nlinarith only [congrArg (fun z => a*q*z) h₃,congrArg (fun z => q*z) h₄]
  rw [← he]
  omega

def eligible (a m : ℕ) : Prop := a%2=1 ∧ m%2=(a/2)%2 ∧
  a*(a-2)^2+a*(a+m+m-2) ≤ 4*(a/3)*(a+m+m-2)
instance (a m : ℕ) : Decidable (eligible a m) := by unfold eligible;infer_instance

theorem head_cases : ∀ i, eligible (nextPair i).1 (nextPair i).2 ↔
    i=52 ∨ i=57 ∨ i=65 := by decide +kernel

#print axioms head_parameters
#print axioms head_cases
end ResearchVerification.Friedland.SquareH2.Additional
end

section
namespace ResearchVerification.Friedland.SquareH2.Additional
open LinearMap Module Matrix
noncomputable section

abbrev Pair := Fin 2 → ℂ
abbrev Triple := Fin 3 → ℂ

theorem last_two (A : Triple →ₗ[ℂ] (Pair × Pair))
    (ht : ∀ u : Pair, ∃ x, (A x).1=u) :
    ∃ v : Pair, (0,v) ∉ range A := by
  by_contra! hh
  have hs : Function.Surjective A := by
    rintro ⟨u,v⟩
    obtain ⟨x,hx⟩ := ht u
    obtain ⟨y,hy⟩ := hh (v-(A x).2)
    refine ⟨x+y,?_⟩
    rw [map_add,hy]
    exact Prod.ext (by simpa using hx) (by simp)
  have h := finrank_range_le A
  rw [range_eq_top.mpr hs] at h
  simp [Pair,Triple,finrank_prod] at h

theorem triple_choice (A : Triple →ₗ[ℂ] (Pair × Pair)) (B : Triple →ₗ[ℂ] (ℂ × Pair))
    (hi : Function.Injective A) (ht : ∀ u : Pair, ∃ x,(A x).1=u)
    (hb : Function.Surjective B) (s : ℂ) :
    ∃ f : Triple, (B f).1=s ∧ ∀ (x : Triple) (c : ℂ),
      A x + (0,c • (B f).2)=0 → x=0 ∧ c=0 := by
  obtain ⟨v,hv⟩ := last_two A ht
  obtain ⟨f,hf⟩ := hb (s,v)
  refine ⟨f,by rw [hf],?_⟩
  intro x c h
  rw [hf] at h
  have hc : c=0 := by
    by_contra hn
    have hr : (0,c • v) ∈ range A := by
      refine ⟨-x,?_⟩
      rw [map_neg,eq_neg_of_add_eq_zero_left h,neg_neg]
    have hh := (range A).smul_mem c⁻¹ hr
    exact hv (by simpa only [Prod.smul_mk,smul_zero,inv_smul_smul₀ hn] using hh)
  refine ⟨hi ?_,hc⟩
  rw [hc,zero_smul,show ((0,0) : Pair × Pair)=0 from rfl,add_zero] at h
  exact h.trans (map_zero A).symm

def trialPair (t : Fin 3 → ℂ) (i : Fin 3) : Pair := ![1,t i ^ 2]

theorem two_nodes (t : Fin 3 → ℂ) (ht : t 0 ^ 2≠t 1 ^ 2) (u : Pair) :
    ∃ x : Triple, (∑ i, x i • trialPair t i) = u := by
  let z := (u 1-u 0*t 1^2)/(t 0^2-t 1^2)
  refine ⟨![z,u 0-z,0],?_⟩
  have he : z*(t 0^2-t 1^2)=u 1-u 0*t 1^2 := div_mul_cancel₀ _ (sub_ne_zero.mpr ht)
  rw [Fin.sum_univ_three]
  funext i
  fin_cases i
  · simp [trialPair]
  · simp [trialPair]
    linear_combination he

#print axioms triple_choice
#print axioms two_nodes

def source (t p : Fin 3 → ℂ) (i : Fin 3) : Pair × Pair :=
  (trialPair t i, ![p i,t i*p i])
def target (t g : Fin 3 → ℂ) (i : Fin 3) : ℂ × Pair :=
  (1, ![g i,t i*g i])
def combine {V : Type} [AddCommGroup V] [Module ℂ V] (b : Fin 3 → V) :
    Triple →ₗ[ℂ] V where
  toFun x := ∑ i,x i • b i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem inj_combine {V : Type} [AddCommGroup V] [Module ℂ V] {b : Fin 3 → V}
    (h : LinearIndependent ℂ b) : Function.Injective (combine b) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  funext i
  exact Fintype.linearIndependent_iff.mp h x hx i

theorem receiver (t p g : Fin 3 → ℂ) (ht : t 0 ^ 2≠t 1 ^ 2)
    (hp : LinearIndependent ℂ (source t p)) (hg : LinearIndependent ℂ (target t g))
    (s : ℂ) :
    ∃ f : Triple, (∑ i, f i)=s ∧ ∀ (x : Triple) (c : ℂ),
      (∑ i,x i)=0 → (∑ i,x i * t i ^ 2)=0 →
      (∑ i,(p i * x i + c * f i * g i))=0 →
      (∑ i,t i * (p i * x i + c * f i * g i))=0 → x=0 ∧ c=0 := by
  have hs : Function.Surjective (combine (target t g)) := by
    rw [← range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_range_of_inj (inj_combine hg)]
    simp [Pair,Triple,finrank_prod]
  have htop (u : Pair) : ∃ x, (combine (source t p) x).1=u := by
    obtain ⟨x,hx⟩ := two_nodes t ht u
    refine ⟨x,?_⟩
    simpa [combine,source,Fin.sum_univ_three] using hx
  obtain ⟨f,hf,h⟩ := triple_choice _ _ (inj_combine hp) htop hs s
  refine ⟨f,by simpa [Fin.sum_univ_three,combine,target] using hf,?_⟩
  intro x c h₀ h₁ h₂ h₃
  apply h x c
  simp only [Fin.sum_univ_three] at h₀ h₁ h₂ h₃
  apply Prod.ext
  · funext i
    fin_cases i
    · simpa [combine,Fin.sum_univ_three,source,trialPair] using h₀
    · simpa [combine,Fin.sum_univ_three,source,trialPair] using h₁
  · funext i
    fin_cases i
    · simp [combine,Fin.sum_univ_three,source,target]
      linear_combination h₂
    · simp [combine,Fin.sum_univ_three,source,target]
      linear_combination h₃

#print axioms receiver
end
end ResearchVerification.Friedland.SquareH2.Additional
end

section
namespace ResearchVerification.Friedland.SquareH2.Additional
open Finset

/-- The omitted indices of a core position. A marked diagonal
position is omitted completely and hence never passed to slot. -/
def omitted (k u v : ℕ) := ({u,v} : Finset ℕ).filter (· < k)
def blockSize (a h k b : ℕ) :=
  if b%h=b/h ∧ b%h<k then 0 else a-(omitted k (b%h) (b/h)).card
def live (h k b : ℕ) := ¬ (b%h=b/h ∧ b%h<k)
def beforeBlock (a h k b : ℕ) := ∑ c ∈ Finset.range b, blockSize a h k c
def slot (a h k b i : ℕ) :=
  beforeBlock a h k b + (i-((omitted k (b%h) (b/h)).filter (· < i)).card)

theorem at_most_two (k u v : ℕ) : (omitted k u v).card ≤ 2 := by
  exact (Finset.card_filter_le _ _).trans
    ((Finset.card_insert_le _ _).trans (by simp))

theorem prefix_mono (a h k b c : ℕ) (hl : b ≤ c) :
    beforeBlock a h k b ≤ beforeBlock a h k c := by
  induction c,hl using Nat.le_induction with
  | base => exact le_rfl
  | succ c _ ih =>
    unfold beforeBlock at *
    rw [sum_range_succ]
    exact ih.trans (Nat.le_add_right _ _)

theorem slot_bounds (a h k b i : ℕ) :
    beforeBlock a h k b + i ≤ slot a h k b i + 2 ∧
    slot a h k b i ≤ beforeBlock a h k b + i := by
  have h₂ := (card_filter_le (omitted k (b%h) (b/h)) (· < i)).trans
    (at_most_two k (b%h) (b/h))
  unfold slot
  omega

theorem no_collision (a h k b c d i : ℕ) (ha : 7 ≤ a) (hd : 0 < d)
    (hsmall : 3*d ≤ a) (hl : live h k b) (hb : b<c) :
    slot a h k b i / d < slot a h k c i / d := by
  have H := prefix_mono a h k (b+1) c hb
  have hb' : beforeBlock a h k (b+1) =
      beforeBlock a h k b + (a-(omitted k (b%h) (b/h)).card) := by
    unfold live at hl
    rw [beforeBlock,sum_range_succ,blockSize,if_neg hl]
    rfl
  rw [hb'] at H
  have h₁ := at_most_two k (b%h) (b/h)
  have h₂ := (slot_bounds a h k b i).2
  have h₃ := (slot_bounds a h k c i).1
  have hg : slot a h k b i+d ≤ slot a h k c i := by omega
  have hh : (slot a h k b i + d)/d ≤ slot a h k c i/d := Nat.div_le_div_right hg
  rw [Nat.add_div_right _ hd] at hh
  exact hh

theorem distinct_first (a h k b c d i : ℕ) (ha : 7 ≤ a) (hd : 0 < d)
    (hsmall : 3*d ≤ a) (hl : live h k b) (hr : live h k c)
    (hg : slot a h k b i / d=slot a h k c i / d) : b=c := by
  rcases lt_trichotomy b c with hh|hh|hh
  · exact ((no_collision a h k b c d i ha hd hsmall hl hh).ne hg).elim
  · exact hh
  · exact ((no_collision a h k c b d i ha hd hsmall hr hh).ne hg.symm).elim

#print axioms distinct_first
end ResearchVerification.Friedland.SquareH2.Additional
end
