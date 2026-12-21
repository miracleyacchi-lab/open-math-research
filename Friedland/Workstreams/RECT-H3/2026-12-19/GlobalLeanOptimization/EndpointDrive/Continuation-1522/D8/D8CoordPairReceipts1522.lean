import D8CoordNormAll1522
import BandNormalizedKernelBridge1200
import D8CoordFormula0to81522
namespace RectangularH3.D8Coordinate1522
open Matrix
open scoped BigOperators
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] colEq e rhs rawX rawY cell topN fullN reducedN actualX actualY
private theorem pivot_all (i q : Fin 57) :
    rhs i (colEq (.inl q)) = if i=q then 1 else 0 :=
  covered_rows1522 (fun i => ∀ q : Fin 57, rhs i (colEq (.inl q)) = if i=q then 1 else 0) pivot_formula0to8 pivot_formula8to16 pivot_formula16to24 pivot_formula24to32 pivot_formula32to40 pivot_formula40to48 pivot_formula48to57 i q
private theorem free_all (i q : Fin 57) :
    rhs i (colEq (.inr q)) = (1009 - topN i q) % 1009 :=
  covered_rows1522 (fun i => ∀ q : Fin 57, rhs i (colEq (.inr q)) = (1009 - topN i q) % 1009) free_formula0to8 free_formula8to16 free_formula16to24 free_formula24to32 free_formula32to40 free_formula40to48 free_formula48to57 i q

def L1522 : Matrix (Fin 57) (Fin 57) (ZMod 1009) := fun i j => (u i j : ZMod 1009)
def A1522 : Matrix (Fin 57) (Fin 114) (ZMod 1009) := physical

private theorem castModNeg (n : Nat) (hn : n < 1009) :
    (((1009 - n) % 1009 : Nat) : ZMod 1009) = -(n : ZMod 1009) := by
  rw [ZMod.natCast_mod, Nat.cast_sub hn.le, show ((1009 : Nat) : ZMod 1009) = 0 by decide, zero_sub]

theorem coef_norm1522 (i : Fin 57) (w : Fin 114) :
    (L1522 * A1522) i w = (rhs i w : ZMod 1009) :=
  Eq.trans (Matrix.mul_apply (M:=L1522) (N:=A1522) (i:=i) (k:=w)) (norm_all1522 i w)

private theorem resPivot1522 (i q : Fin 57) :
    (rhs i (colEq (.inl q)) : ZMod 1009) =
      (1 : Matrix (Fin 57) (Fin 57) (ZMod 1009)) i q := by
  rw [pivot_all, Matrix.one_apply]
  split <;> rfl

private theorem resFree1522 (i q : Fin 57) :
    (rhs i (colEq (.inr q)) : ZMod 1009) = -reducedN (colEq (.inl i)) q := by
  rw [free_all, pivot_read1522]
  exact castModNeg (topN i q) (by unfold topN; exact Nat.mod_lt _ (by decide))

theorem normalization_table1522 (i : Fin 57) (q : Fin 57 ⊕ Fin 57) :
    (L1522 * A1522) i (colEq q) =
      q.elim (fun f => (1 : Matrix (Fin 57) (Fin 57) (ZMod 1009)) i f)
        (fun f => -reducedN (colEq (.inl i)) f) := by
  cases q with
  | inl t => exact (coef_norm1522 i (colEq (.inl t))).trans (resPivot1522 i t)
  | inr t => exact (coef_norm1522 i (colEq (.inr t))).trans (resFree1522 i t)

#print axioms normalization_table1522
end RectangularH3.D8Coordinate1522
