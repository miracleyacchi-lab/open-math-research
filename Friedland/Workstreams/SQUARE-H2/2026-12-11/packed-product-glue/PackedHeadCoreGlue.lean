import ResearchVerification.Friedland.SquareH2.FixedHeadCoreCheck

/-! The checked products are used directly, without replaying elimination. -/
namespace ResearchVerification.Friedland.SquareH2.PackedHeadCoreGlue
open Matrix
open HeadCoreFiniteKernel (F localVec split_row)
open scoped BigOperators

variable {s h b c l t : ℕ}

def border (A : Matrix (Fin l) (Fin (b+c)) F) (o : Fin b → Fin l) :
    Matrix (Fin b) (Fin b) F :=
  fun i j => A (o i) ((finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)) (.inl j))

def zeroBorder (R : Matrix (Fin t) (Fin c) F) : Matrix (Fin t) (Fin (b+c)) F :=
  fun i j => Sum.elim (fun _ : Fin b => 0) (R i)
    ((finSumFinEquiv : Fin b ⊕ Fin c ≃ Fin (b+c)).symm j)

def stack (C : Matrix (Fin s) (Fin c) F) (R : Fin h → Matrix (Fin t) (Fin c) F)
    (choose : Fin c → Fin s ⊕ (Fin h × Fin t)) : Matrix (Fin c) (Fin c) F :=
  fun i j => match choose i with
  | .inl u => C u j
  | .inr (u,v) => R u v j

private theorem left_zero {n k : ℕ} (L : Matrix (Fin n) (Fin k) F)
    (M : Matrix (Fin k) (Fin n) F) (H : L*M=1)
    (v : Fin n → F) (hv : M.mulVec v=0) : v=0 := by
  have hh := congrArg L.mulVec hv
  rw [Matrix.mulVec_mulVec,H,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact hh

theorem local_zero (C : Matrix (Fin s) (Fin c) F)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) F)
    (o : Fin h → Fin b → Fin l)
    (V : Fin h → Matrix (Fin b) (Fin b) F)
    (Q : Fin h → Matrix (Fin t) (Fin l) F)
    (R : Fin h → Matrix (Fin t) (Fin c) F)
    (choose : Fin c → Fin s ⊕ (Fin h × Fin t))
    (W : Matrix (Fin c) (Fin c) F)
    (hV : ∀ i,V i*border (A i) (o i)=1)
    (hQ : ∀ i,Q i*A i=zeroBorder (b:=b) (R i))
    (hW : W*stack C R choose=1)
    (v : Fin c → F) (z : Fin h → Fin b → F)
    (hc : C.mulVec v=0)
    (ha : ∀ i,(A i).mulVec (localVec v (z i))=0) : v=0 ∧ ∀ i,z i=0 := by
  have hr (i : Fin h) : (R i).mulVec v=0 := by
    have hh := congrArg (Q i).mulVec (ha i)
    rw [Matrix.mulVec_mulVec,hQ i,Matrix.mulVec_zero] at hh
    funext u
    have H := congrFun hh u
    rw [split_row] at H
    simpa [zeroBorder,Matrix.mulVec,dotProduct] using H
  have hs : (stack C R choose).mulVec v=0 := by
    funext i
    cases H : choose i with
    | inl u => simpa [stack,Matrix.mulVec,dotProduct,H] using congrFun hc u
    | inr p =>
      rcases p with ⟨j,k⟩
      simpa [stack,Matrix.mulVec,dotProduct,H] using congrFun (hr j) k
  have hv := left_zero W (stack C R choose) hW v hs
  refine ⟨hv,?_⟩
  intro i
  apply left_zero (V i) (border (A i) (o i)) (hV i)
  funext j
  have H := congrFun (ha i) (o i j)
  rw [split_row,hv] at H
  simpa [border,Matrix.mulVec,dotProduct] using H

#print axioms local_zero
end ResearchVerification.Friedland.SquareH2.PackedHeadCoreGlue
