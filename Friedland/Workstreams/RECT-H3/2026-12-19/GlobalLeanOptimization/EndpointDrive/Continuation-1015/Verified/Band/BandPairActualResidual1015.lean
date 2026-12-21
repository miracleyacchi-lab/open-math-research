import BandPairKernelCompose
import Mathlib.Algebra.BigOperators.Fin

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped Matrix BigOperators
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
set_option maxRecDepth 5000
set_option maxHeartbeats 2800000

def pairPivotFreeSplit1015 : Fin 135 ⊕ Fin 34 ≃ (Fin 13 × Fin 13) :=
  (finSumFinEquiv : Fin 135 ⊕ Fin 34 ≃ Fin 169).trans
    (finProdFinEquiv : Fin 13 × Fin 13 ≃ Fin 169).symm

theorem pairPilotFree_split1015 (i : Fin 34) :
    pairPivotFreeSplit1015 (.inr i) = pairPilotFree i := by
  fin_cases i <;> rfl

def pairActualPivot1015 : Matrix (Fin 135) (Fin 135) (ZMod 1009) :=
  pilotPairMatrix.submatrix id (fun i => pairPivotFreeSplit1015 (.inl i))
def pairActualFree1015 : Matrix (Fin 135) (Fin 34) (ZMod 1009) :=
  pilotPairMatrix.submatrix id (fun i => pairPivotFreeSplit1015 (.inr i))

private def pairJoin1015 (p : Fin 135 → ZMod 1009) (f : Fin 34 → ZMod 1009)
    (t : Fin 13 × Fin 13) : ZMod 1009 :=
  Sum.elim p f (pairPivotFreeSplit1015.symm t)

private theorem pairJoin_left1015 (p : Fin 135 → ZMod 1009) (f : Fin 34 → ZMod 1009) (i : Fin 135) :
    pairJoin1015 p f (pairPivotFreeSplit1015 (.inl i)) = p i := by
  simp only [pairJoin1015,Equiv.symm_apply_apply,Sum.elim_inl]

private theorem pairJoin_right1015 (p : Fin 135 → ZMod 1009) (f : Fin 34 → ZMod 1009) (i : Fin 34) :
    pairJoin1015 p f (pairPivotFreeSplit1015 (.inr i)) = f i := by
  simp only [pairJoin1015,Equiv.symm_apply_apply,Sum.elim_inr]

private theorem pairJoin_mul1015 (p : Fin 135 → ZMod 1009) (f : Fin 34 → ZMod 1009) :
    pilotPairMatrix.mulVec (pairJoin1015 p f) =
      pairActualPivot1015.mulVec p + pairActualFree1015.mulVec f := by
  funext r
  simp only [Matrix.mulVec_apply_eq_sum, Pi.add_apply,
    pairActualPivot1015,pairActualFree1015,Matrix.submatrix_apply,id_eq]
  rw [← pairPivotFreeSplit1015.sum_comp, Fintype.sum_sum_type]
  simp only [pairJoin_left1015,pairJoin_right1015]

def PairActualReconstruction1015 : Prop :=
  ∀ v : Fin 13 × Fin 13 → ZMod 1009, pilotPairMatrix.mulVec v = 0 →
    pairPilotN.mulVec (v ∘ pairPilotFree) = v

/-- Exact remaining clauses of the pair reconstruction. The free-coordinate
identity is already accepted. This does not check AN or the pivot itself. -/
theorem pair_actual_reconstruction_iff1015 :
    PairActualReconstruction1015 ↔
      (pilotPairMatrix * pairPilotN = 0 ∧ Function.Injective pairActualPivot1015.mulVec) := by
  constructor
  · intro h
    have hp0 (p : Fin 135 → ZMod 1009) (hp : pairActualPivot1015.mulVec p = 0) : p=0 := by
      have hz : pilotPairMatrix.mulVec (pairJoin1015 p 0)=0 := by
        rw [pairJoin_mul1015,hp,Matrix.mulVec_zero,add_zero]
      have hf : pairJoin1015 p 0 ∘ pairPilotFree = (0 : Fin 34 → ZMod 1009) := by
        funext j
        simp only [Function.comp_apply,←pairPilotFree_split1015,pairJoin_right1015]
      have w := h _ hz
      rw [hf,Matrix.mulVec_zero] at w
      funext j
      simpa only [Pi.zero_apply,pairJoin_left1015] using (congrFun w (pairPivotFreeSplit1015 (.inl j))).symm
    have hp : Function.Injective pairActualPivot1015.mulVec := by
      intro p q he
      apply sub_eq_zero.mp
      apply hp0
      rw [Matrix.mulVec_sub,he,sub_self]
    refine ⟨Matrix.mulVec_injective ?_,hp⟩
    funext f
    obtain ⟨p,hpf⟩ := Finite.surjective_of_injective hp (-(pairActualFree1015.mulVec f))
    have hz : pilotPairMatrix.mulVec (pairJoin1015 p f) = 0 := by
      rw [pairJoin_mul1015,hpf,neg_add_cancel]
    have hf : pairJoin1015 p f ∘ pairPilotFree = f := by
      funext j
      simp only [Function.comp_apply,←pairPilotFree_split1015,pairJoin_right1015]
    have hfN : pairPilotN.mulVec f = pairJoin1015 p f := by
      have w := h _ hz
      rw [hf] at w
      exact w
    rw [←Matrix.mulVec_mulVec,hfN,hz,Matrix.zero_mulVec]
  · rintro ⟨hN,hp⟩ v hv
    let f := v ∘ pairPilotFree
    let z := v - pairPilotN.mulVec f
    have hf (i : Fin 34) : z (pairPilotFree i)=0 := by
      have h := congrFun (congrArg (fun M : Matrix (Fin 34) (Fin 34) (ZMod 1009) =>
        M.mulVec f) pairPilotN_free) i
      change pairPilotN.mulVec f (pairPilotFree i) =
        (1 : Matrix (Fin 34) (Fin 34) (ZMod 1009)).mulVec f i at h
      rw [Matrix.one_mulVec] at h
      exact sub_eq_zero.mpr h.symm
    have hz : pilotPairMatrix.mulVec z=0 := by
      change pilotPairMatrix.mulVec (v-pairPilotN.mulVec f)=0
      rw [Matrix.mulVec_sub,hv,Matrix.mulVec_mulVec,hN,Matrix.zero_mulVec,sub_zero]
    let p : Fin 135 → ZMod 1009 := fun j => z (pairPivotFreeSplit1015 (.inl j))
    have hs : pairJoin1015 p 0 = z := by
      funext t
      obtain ⟨i,rfl⟩ := pairPivotFreeSplit1015.surjective t
      cases i with
      | inl j => exact pairJoin_left1015 p 0 j
      | inr j => rw [pairJoin_right1015,pairPilotFree_split1015,hf,Pi.zero_apply]
    have hzero : pairActualPivot1015.mulVec p = 0 := by
      have h := pairJoin_mul1015 p 0
      rw [hs,hz,Matrix.mulVec_zero,add_zero] at h
      exact h.symm
    have hP0 : p=0 := hp (hzero.trans (Matrix.mulVec_zero _).symm)
    have hzz : z=0 := by
      rw [←hs,hP0]
      funext t
      unfold pairJoin1015
      cases pairPivotFreeSplit1015.symm t <;> rfl
    exact (sub_eq_zero.mp hzz).symm

#print axioms pairPilotFree_split1015
#print axioms pair_actual_reconstruction_iff1015
end RectangularH3.LowDeficit.BAND
