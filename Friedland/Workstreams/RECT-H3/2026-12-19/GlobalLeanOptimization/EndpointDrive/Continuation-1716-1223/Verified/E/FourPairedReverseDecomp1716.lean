import FourPairedSideData1716
namespace RectangularH3.Four.V24
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- V24 §6.24: read the same actual maps P1,P2 and α in the original B
space. A full δ-row restriction of αP1 to ker P2 gives the actual
partner axes. Their complement is exactly B0=ker(αP1), not an
independently chosen decomposition. -/
theorem paired_reverse_decomposition1716 {b K δ:ℕ}
    (P1 P2:Matrix (Fin K) (Fin b) ℂ) (A:Matrix (Fin δ) (Fin K) ℂ)
    (hAnn:A*P2=0)
    (hRank:∀z:Fin δ→ℂ,∃x:Fin b→ℂ,P2.mulVec x=0 ∧ (A*P1).mulVec x=z) :
    ∃S:Matrix (Fin b) (Fin δ) ℂ,
      P2*S=0 ∧ (A*P1)*S=1 ∧ Function.Injective S.mulVec ∧
      ∀x:Fin b→ℂ,
        let x0:=x-S.mulVec ((A*P1).mulVec x)
        (A*P1).mulVec x0=0 ∧
        A.mulVec (P1.mulVec x0)=0 ∧ A.mulVec (P2.mulVec x0)=0 ∧
        x=x0+S.mulVec ((A*P1).mulVec x) := by
  classical
  choose bs hP2 hP1 using fun s:Fin δ=>hRank (Pi.single s 1)
  let S:Matrix (Fin b) (Fin δ) ℂ:=fun i s=>bs s i
  have h2:P2*S=0:=by
    ext i j
    change P2.mulVec (bs j) i=0
    rw [hP2]
    rfl
  have h1:(A*P1)*S=1:=by
    ext i j
    change (A*P1).mulVec (bs j) i=(1:Matrix (Fin δ) (Fin δ) ℂ) i j
    rw [hP1]
    simp [Pi.single_apply,Matrix.one_apply]
  have hRead(z:Fin δ→ℂ):(A*P1).mulVec (S.mulVec z)=z:=by
    rw [Matrix.mulVec_mulVec,h1,Matrix.one_mulVec]
  refine ⟨S,h2,h1,?_,?_⟩
  · intro x y h
    have hh:=congrArg (fun u=> (A*P1).mulVec u) h
    rwa [hRead,hRead] at hh
  · intro x
    dsimp only
    have hz:(A*P1).mulVec (x-S.mulVec ((A*P1).mulVec x))=0:=by
      rw [Matrix.mulVec_sub,hRead,sub_self]
    refine ⟨hz,?_,?_,by abel⟩
    · rwa [Matrix.mulVec_mulVec]
    · rw [Matrix.mulVec_mulVec,hAnn,Matrix.zero_mulVec]

#print axioms paired_reverse_decomposition1716
end
end RectangularH3.Four.V24
