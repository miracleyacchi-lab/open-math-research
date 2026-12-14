import Gram

namespace ResearchVerification.Friedland.SquareH2.DiagonalStack.Gram

open Matrix LiteralParameterGlue Frozen
open scoped Matrix BigOperators
noncomputable section
local instance prRepeat : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩

set_option maxHeartbeats 1200000 in
theorem periodic (c : Profile) (b e : Fin c.q)
    (he : b.val % c.copies=e.val % c.copies) : localRows c b=localRows c e := by
  unfold localRows reduced
  rw [← mapLocal,← mapLocal]
  have hh : localMatrix (data c) b=localMatrix (data c) e := by
    ext i j
    unfold localMatrix localAt
    rcases h : localCode j with ⟨x,y,z⟩
    rcases h' : leCode.symm i with ⟨t,i|(u|u)|(v|v)⟩|⟨t,u|v⟩ <;>
      rcases y with y|y <;> rcases z with z|z <;>
      simp [localEq,entry,axisAt,X,Y,Z,data,long,start,he]
  rw [hh]

def owner (c : Profile) (hc : 1≤c.copies) (b : Fin c.q) : Fin c.copies :=
  ⟨b.val % c.copies, Nat.mod_lt _ hc⟩

def block (c : Profile) (hq : c.copies ≤ c.q) (i : Fin c.copies) :=
  localRows c (Fin.castLE hq i)

def headMatrix (c : Profile) (hq : c.copies ≤ c.q) (i : Fin c.copies) :=
  let M := block c hq i
  (center M)ᵀ * residual (border M) (center M)

def aggregate (c : Profile) (hc : 1 ≤ c.copies) (hq : c.copies ≤ c.q) :
    Matrix (Fin (nc c.a c.h)) (Fin (nc c.a c.h)) R :=
  normal (coreMatrix (reduced c)) + ∑ t : Fin c.copies,
    Matrix.of fun i j => (headMatrix c hq t) i j *
      ∑ b ∈ Finset.univ.filter (fun b => owner c hc b=t), wt c b i * wt c b j

theorem block_eq (c : Profile) (hc : 1≤c.copies) (hq : c.copies≤c.q)
    (i : Fin c.copies) (b : Fin c.q) (hb : owner c hc b=i) :
    localRows c b=block c hq i := by
  apply periodic
  change _ = i.val % c.copies
  rw [Nat.mod_eq_of_lt i.isLt]
  exact congrArg Fin.val hb

theorem aggregate_eq (c : Profile) (hc : 1 ≤ c.copies) (hq : c.copies ≤ c.q) :
    aggregate c hc hq=total (coreMatrix (reduced c)) (localRows c) (wt c) := by
  unfold aggregate total
  apply congrArg (normal (coreMatrix (reduced c)) + ·)
  rw [← Finset.sum_fiberwise Finset.univ (owner c hc)
    (fun b => moment (localRows c b) (wt c b))]
  refine Finset.sum_congr rfl fun t _ => ?_
  ext i j
  rw [Matrix.of_apply,Finset.mul_sum,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b hb => ?_
  have he := (Finset.mem_filter.mp hb).2
  rw [block_eq c hc hq t b he]
  unfold moment headMatrix
  rw [Matrix.mul_diagonal,Matrix.mul_assoc (diagonal _),Matrix.diagonal_mul]
  ring

def Compact (c : Profile) : Prop :=
  ∃ hc : 1≤c.copies, ∃ hq : c.copies ≤ c.q,
    (∀ i,IsUnit (normal (border (block c hq i))).det) ∧
    IsUnit (aggregate c hc hq).det

theorem compact_iff (c : Profile) (hc : 1≤c.copies) (hq : c.copies≤c.q) :
    Compact c ↔ Good c := by
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    rw [aggregate_eq] at h₄
    refine ⟨fun b => ?_,h₄⟩
    rw [block_eq c h₁ h₂ _ b rfl]
    exact h₃ _
  · rintro ⟨h₁,h₂⟩
    refine ⟨hc,hq,fun i => h₁ _,?_⟩
    rwa [aggregate_eq]

def CompactTests : Prop := ∀ j : Fin 90, Compact (atIndex (seed j))

theorem compact_tests_iff : CompactTests ↔ Tests := by
  unfold CompactTests Tests
  apply forall_congr'
  intro j
  have h := aligned (seed j)
  simp only [agrees,decide_eq_true_eq] at h
  exact compact_iff _ h.2.2.2.2.2.1 h.2.2.2.2.2.2

theorem exact_of_compact (h : CompactTests) : H2AnchorEquivalence.H2Exact :=
  exact_of_tests (compact_tests_iff.mp h)
/-- The determinant and the formal inverse are both certified by one product. -/
theorem inverse_product {n : ℕ} (A X : Matrix (Fin n) (Fin n) R) (h : A*X=1) :
    IsUnit A.det ∧ A⁻¹=X := by
  have hu : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    intro he
    have e := congrArg Matrix.det h
    rw [Matrix.det_mul,Matrix.det_one,he,zero_mul] at e
    exact zero_ne_one e
  refine ⟨hu,?_⟩
  calc
    _ = A⁻¹ * (A * X) := by rw [h,Matrix.mul_one]
    _ = X := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]

abbrev Factors (c : Profile) :=
  Fin c.copies → Matrix (Fin (nb c.a c.h)) (Fin (nb c.a c.h)) R

def rawHead (c : Profile) (hq : c.copies ≤ c.q) (P : Factors c) (i : Fin c.copies) :=
  let B := border (block c hq i)
  let E := center (block c hq i)
  Eᵀ * (E - B * (P i * (Bᵀ * E)))

def rawTotal (c : Profile) (hc : 1 ≤ c.copies) (hq : c.copies ≤ c.q)
    (P : Factors c) : Matrix (Fin (nc c.a c.h)) (Fin (nc c.a c.h)) R :=
  normal (coreMatrix (reduced c)) + ∑ t : Fin c.copies,
    Matrix.of fun i j => (rawHead c hq P t) i j *
      ∑ b ∈ Finset.univ.filter (fun b => owner c hc b=t), wt c b i * wt c b j

def Products (c : Profile) : Prop :=
  ∃ hc : 1≤c.copies, ∃ hq : c.copies ≤ c.q, ∃ P : Factors c,
    ∃ Q : Matrix (Fin (nc c.a c.h)) (Fin (nc c.a c.h)) R,
      (∀ i, normal (border (block c hq i)) * P i = 1) ∧
      rawTotal c hc hq P * Q = 1

theorem raw_eq (c : Profile) (hc : 1 ≤ c.copies) (hq : c.copies ≤ c.q) (P : Factors c)
    (hP : ∀ i,normal (border (block c hq i)) * P i=1) :
    rawTotal c hc hq P=aggregate c hc hq := by
  have h : rawHead c hq P=headMatrix c hq := by
    funext i
    have e := (inverse_product _ _ (hP i)).2
    simp only [rawHead,headMatrix,residual,e]
  unfold rawTotal aggregate
  rw [h]

theorem products_iff (c : Profile) : Products c ↔ Compact c := by
  constructor
  · rintro ⟨hc,hq,P,Q,hP,hQ⟩
    rw [raw_eq c hc hq P hP] at hQ
    exact ⟨hc,hq,fun i => (inverse_product _ _ (hP i)).1,(inverse_product _ _ hQ).1⟩
  · rintro ⟨hc,hq,hB,hG⟩
    let P : Factors c := fun i => (normal (border (block c hq i)))⁻¹
    have hP (i) : normal (border (block c hq i))*P i=1 :=
      Matrix.mul_nonsing_inv _ (hB i)
    refine ⟨hc,hq,P,(aggregate c hc hq)⁻¹,hP,?_⟩
    rw [raw_eq _ _ _ _ hP,Matrix.mul_nonsing_inv _ hG]

def InverseTests : Prop := ∀ j : Fin 90, Products (atIndex (seed j))

theorem exact_of_products (h : InverseTests) : H2AnchorEquivalence.H2Exact :=
  exact_of_compact fun j => (products_iff _).mp (h j)

end
end ResearchVerification.Friedland.SquareH2.DiagonalStack.Gram
