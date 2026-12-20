import BandWindow0PhysicalReadback

namespace RectangularH3.LowDeficit.BAND
open Matrix
open scoped BigOperators Matrix
local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private noncomputable def win0_exact_equiv_from_reconstruction
    (A : Matrix (Fin 24) (Fin 30) (ZMod 1009))
    (N : Matrix (Fin 30) (Fin 6) (ZMod 1009))
    (hAN : A*N=0)
    (hFree : N.submatrix (fun f => win0Split (.inr f)) id=1)
    (hReconstruct : ∀ v, A.mulVec v=0 →
      N.mulVec (fun f => v (win0Split (.inr f)))=v) :
    (Fin 6 → ZMod 1009) ≃ₗ[ZMod 1009] LinearMap.ker A.mulVecLin where
  toFun f := ⟨N.mulVec f, LinearMap.mem_ker.mpr (by
    change A.mulVec (N.mulVec f)=0
    rw [Matrix.mulVec_mulVec,hAN,Matrix.zero_mulVec])⟩
  invFun v f := v.val (win0Split (.inr f))
  left_inv f := by
    funext i
    have h := congrFun (congrArg (fun B : Matrix (Fin 6) (Fin 6) (ZMod 1009) =>
      B.mulVec f) hFree) i
    rw [Matrix.one_mulVec] at h
    exact h
  right_inv v := Subtype.ext (hReconstruct v.val v.property)
  map_add' f g := Subtype.ext (N.mulVecLin.map_add f g)
  map_smul' a f := Subtype.ext (N.mulVecLin.map_smul a f)

/-- The actual first window has the following complete kernel parametrization
once its literal receipts are supplied. All six coefficients are retained. -/
noncomputable def win0ExactKernelEquiv
    (hA : win0Physical win0K = win0A) (hN : win0A*win0N=0)
    (hL : (win0L*win0A).submatrix id (fun p => win0Split (.inl p))=1) :
    (Fin 6 → ZMod 1009) ≃ₗ[ZMod 1009] LinearMap.ker (win0Physical win0K).mulVecLin :=
  win0_exact_equiv_from_reconstruction (win0Physical win0K) win0N
    ((congrArg (· * win0N) hA).trans hN) win0_free_literal
    (win0_physical_exact_of_receipts win0K hA hN hL)

/-- Window 0 stops at 3 and retires indices below 2. This is exactly
the original slice-2 readout within the 30 input coordinates. -/
def win0Slice2Pos (i : Fin 10) : Fin 30 :=
  ⟨20+i.val,by have := i.isLt; omega⟩

def win0CarryReadout : Matrix (Fin 34) (Fin 6) (ZMod 1009) :=
  win0K 2 * win0N.submatrix win0Slice2Pos id

private theorem win0_readout_mulVec
    (G : Matrix (Fin 34) (Fin 10) (ZMod 1009))
    (N : Matrix (Fin 30) (Fin 6) (ZMod 1009))
    (f : Fin 6 → ZMod 1009) :
    (G * N.submatrix win0Slice2Pos id).mulVec f =
      G.mulVec (fun i => N.mulVec f (win0Slice2Pos i)) := by
  rw [←Matrix.mulVec_mulVec]
  rfl

theorem win0_carry_readout_exact (f : Fin 6 → ZMod 1009) :
    win0CarryReadout.mulVec f =
      (win0K 2).mulVec (fun i => win0N.mulVec f (win0Slice2Pos i)) :=
  win0_readout_mulVec (win0K 2) win0N f

/-- The real live-coefficient payload for window 1:
six old parameters, then the two fresh 10-coordinate slices 3 and 4.
The old space itself is never collapsed to the rank of its readout. -/
def win1FirstLiveColumns
    (K3 K4 : Matrix (Fin 34) (Fin 10) (ZMod 1009)) :
    Matrix (Fin 34) (Fin 6 ⊕ (Fin 10 ⊕ Fin 10)) (ZMod 1009) :=
  fun i t => match t with
  | .inl j => (pilot1395.bandWeight 1 2 : ZMod 1009) * win0CarryReadout i j
  | .inr (.inl j) => (pilot1395.bandWeight 1 3 : ZMod 1009) * K3 i j
  | .inr (.inr j) => (pilot1395.bandWeight 1 4 : ZMod 1009) * K4 i j

theorem win1_first_live_column_action
    (K3 K4 : Matrix (Fin 34) (Fin 10) (ZMod 1009))
    (u : Fin 6 → ZMod 1009) (v w : Fin 10 → ZMod 1009) (i : Fin 34) :
    (win1FirstLiveColumns K3 K4).mulVec (Sum.elim u (Sum.elim v w)) i =
    (pilot1395.bandWeight 1 2 : ZMod 1009) * win0CarryReadout.mulVec u i +
      ((pilot1395.bandWeight 1 3 : ZMod 1009) * K3.mulVec v i +
        (pilot1395.bandWeight 1 4 : ZMod 1009) * K4.mulVec w i) := by
  simp only [Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type,win1FirstLiveColumns,
    Sum.elim_inl,Sum.elim_inr,Finset.mul_sum,mul_assoc]

#print axioms win0ExactKernelEquiv
#print axioms win0_carry_readout_exact
#print axioms win1_first_live_column_action
end RectangularH3.LowDeficit.BAND
