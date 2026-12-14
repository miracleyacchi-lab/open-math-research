import SeedData
import Trim

namespace ResearchVerification.Friedland.SquareH2.DiagonalStack.Gram

open Matrix LiteralParameterGlue HeadCoreJointLift
open scoped BigOperators Matrix
noncomputable section
variable {K : Type} [Field K] {n u m t : ℕ}

def border (M : Matrix (Fin m) (Fin (u+n)) K) : Matrix (Fin m) (Fin u) K :=
  fun i j => M i (finSumFinEquiv (.inl j))
def center (M : Matrix (Fin m) (Fin (u+n)) K) : Matrix (Fin m) (Fin n) K :=
  fun i j => M i (finSumFinEquiv (.inr j))

theorem split (M : Matrix (Fin m) (Fin (u+n)) K) (v : Fin n → K) (z : Fin u → K) :
    M *ᵥ localVec v z=border M *ᵥ z+center M *ᵥ v := by
  funext i
  simp only [mulVec,dotProduct,Pi.add_apply]
  rw [← (finSumFinEquiv : Fin u ⊕ Fin n ≃ Fin (u+n)).sum_comp,Fintype.sum_sum_type]
  simp only [localVec,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,border,center]

def normal (B : Matrix (Fin m) (Fin u) K) := Bᵀ * B

def residual (B : Matrix (Fin m) (Fin u) K) (E : Matrix (Fin m) (Fin n) K) :=
  E - B * ((normal B)⁻¹ * (Bᵀ * E))

theorem recover (B : Matrix (Fin m) (Fin u) K) (h : IsUnit (normal B).det)
    (z : Fin u → K) : (normal B)⁻¹ *ᵥ (Bᵀ *ᵥ (B *ᵥ z))=z := by
  rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,show Bᵀ * B=normal B from rfl,
      nonsing_inv_mul _ h,one_mulVec]

theorem vanish (B : Matrix (Fin m) (Fin u) K) (E : Matrix (Fin m) (Fin n) K)
    (h : IsUnit (normal B).det) (v : Fin n → K) (z : Fin u → K)
    (he : B *ᵥ z+E *ᵥ v=0) : residual B E *ᵥ v=0 := by
  have te : E *ᵥ v= -(B *ᵥ z) := by rw [eq_neg_iff_add_eq_zero,add_comm];exact he
  simp only [residual,sub_mulVec,← mulVec_mulVec,te,mulVec_neg,recover B h,sub_self]

theorem no_border (M : Matrix (Fin m) (Fin (u+n)) K) (h : IsUnit (normal (border M)).det)
    (z : Fin u → K) (he : M *ᵥ localVec (0 : Fin n → K) z=0) : z=0 := by
  rw [split,mulVec_zero,add_zero] at he
  rw [← recover (border M) h z,he,mulVec_zero,mulVec_zero]

def moment (M : Matrix (Fin m) (Fin (u+n)) K) (w : Fin n → K) :=
  diagonal w * (center M)ᵀ * residual (border M) (center M) * diagonal w

def total {l : ℕ} (C : Matrix (Fin l) (Fin n) K) (M : Fin t → Matrix (Fin m) (Fin (u+n)) K)
    (w : Fin t → Fin n → K) := normal C + ∑ b, moment (M b) (w b)

theorem combined {l : ℕ} (C : Matrix (Fin l) (Fin n) K)
    (M : Fin t → Matrix (Fin m) (Fin (u+n)) K) (w : Fin t → Fin n → K)
    (h : IsUnit (total C M w).det) (v : Fin n → K) (hv : C *ᵥ v=0)
    (hr : ∀ b, residual (border (M b)) (center (M b)) *ᵥ (fun i => w b i*v i)=0) :
    v=0 := by
  have he (b : Fin t) : moment (M b) (w b) *ᵥ v=0 := by
    have hd : diagonal (w b) *ᵥ v=fun i => w b i*v i := funext (mulVec_diagonal _ _)
    rw [moment,← mulVec_mulVec,hd,← mulVec_mulVec,hr b,mulVec_zero]
  have hz (s : Finset (Fin t)) : (∑ b ∈ s,moment (M b) (w b)) *ᵥ v=0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih => rw [Finset.sum_insert hb,add_mulVec,he,ih,add_zero]
  have ht : total C M w *ᵥ v=0 := by
    rw [total,add_mulVec,normal,← mulVec_mulVec,hv,mulVec_zero,hz,add_zero]
  have he' := congrArg (fun y => (total C M w)⁻¹ *ᵥ y) ht
  simpa only [mulVec_mulVec,nonsing_inv_mul _ h,one_mulVec,mulVec_zero] using he'

open Frozen
abbrev R := ZMod 1009
local instance pr : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
def wt (c : Profile) (b : Fin c.q) (i : Fin (nc c.a c.h)) := mult c b (crCode.symm i).1

def rowScale (c : Profile) : Matrix (Fin (nl c.a c.h c.k)) (Fin (nl c.a c.h c.k)) R :=
  diagonal fun i =>
    if (c.a,c.m)=(11,441) then (i.val+2 : R)
    else if (c.a,c.m)=(9,217) ∨ (c.a,c.m)=(13,36) then (i.val+1 : R) else 1

def localRows (c : Profile) (b : Fin c.q) :=
  rowScale c * localMatrix (reduced c) b

def Good (c : Profile) : Prop :=
  (∀ b, IsUnit (normal (border (localRows c b))).det) ∧
  IsUnit (total (coreMatrix (reduced c)) (localRows c) (wt c)).det

theorem prove_case (c : Profile) (hk : c.k≤c.a) (ha : 2≤c.a)
    (hm : c.m=c.q*2+c.h) (hr : SquareWidthAnchors.expected c.a c.m=c.q*c.a+c.k)
    (H : Good c) : SquareWidthAnchors.BoundedSquare c.a c.m := by
  apply bounded_of_modular _ _ _ _ _ ha hm hr (scale (data c) (coeffs c))
  rw [map_scale]
  change ∀ f, (jointMatrix (scale (reduced c) (mult c))).mulVec f=0 → f=0
  apply HeadCoreJointLift.kernel
  intro v z hv hz
  rw [core_same] at hv
  have hloc (b : Fin c.q) : localRows c b *ᵥ
      localVec (coreScale (mult c b) v) (borderScale (mult c b) (z b))=0 := by
    rw [localRows,← mulVec_mulVec,move (reduced c) (mult c) _ (coord c hk) b v _ (hz b),
      mulVec_zero]
  have hv' : v=0 := by
    refine combined _ _ _ H.2 v hv ?_
    intro b
    have he := hloc b
    rw [split] at he
    exact vanish _ _ (H.1 b) _ _ he
  refine ⟨hv',?_⟩
  subst v
  intro b
  have he := hloc b
  have h0 : coreScale (mult c b) (0 : Fin (nc c.a c.h) → R)=0 := by
    funext j
    simp [coreScale]
  rw [h0] at he
  have hh := no_border (localRows c b) (H.1 b) _ he
  funext j
  exact (mul_eq_zero.mp (congrFun hh j)).resolve_left (mult_ne c b _)

theorem at_index (i : Fin 107) (H : Good (atIndex i)) :
    SquareWidthAnchors.BoundedSquare (ClosedAxes.item i).1 (ClosedAxes.item i).2 := by
  have ha := aligned i
  simp only [agrees,decide_eq_true_eq] at ha
  obtain ⟨eq,hs,hm,hr,hk,_⟩ := ha
  rw [ClosedAxes.item,← eq]
  exact prove_case _ hk hs hm hr H


def seed (j : Fin 90) : Fin 107 :=
  let i := Trim.indices[j.val]?.getD 0
  let t := Further.idxs[i.val]?.getD 0
  Smaller.pending[t.val]?.getD 0

theorem seed_pair (j : Fin 90) : ClosedAxes.item (seed j)=Trim.pair j := rfl

def Tests : Prop := ∀ j : Fin 90, Good (atIndex (seed j))

theorem exact_of_tests (h : Tests) : H2AnchorEquivalence.H2Exact := by
  apply Trim.iff_left.mpr
  intro j
  rw [← seed_pair]
  exact at_index (seed j) (h j)

end
end ResearchVerification.Friedland.SquareH2.DiagonalStack.Gram
