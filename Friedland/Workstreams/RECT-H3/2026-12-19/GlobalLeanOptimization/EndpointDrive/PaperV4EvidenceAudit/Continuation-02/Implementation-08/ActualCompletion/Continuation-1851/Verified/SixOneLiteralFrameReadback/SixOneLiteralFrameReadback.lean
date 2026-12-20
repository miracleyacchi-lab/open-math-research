import SixOneLiteralReceiverRing

namespace RectangularH3.FirstAxes.SixOne
open MvPolynomial Matrix
noncomputable section

theorem literalMiddleNumerator_readback {G B C L : Type*} [Fintype B] [DecidableEq B]
    (p : ReceiverParams G B C L → ℂ) (g src : G) (i j : B)
    (hg : eval (p ∘ Sum.inl) (rawOwnerFrame (B:=B) g).det ≠ 0) :
    eval p (literalMiddleNumerator g src i j) =
      eval (p ∘ Sum.inl) (rawOwnerFrame (B:=B) g).det *
      ((((rawOwnerFrame g).map (eval (p ∘ Sum.inl)))⁻¹ *
        (rawOwnerFrame src).map (eval (p ∘ Sum.inl))) i j) := by
  rw [literalMiddleNumerator,liftOwnerPoly_eval]
  have hm : ((rawOwnerFrame (B:=B) g).adjugate * rawOwnerFrame src).map
      (eval (p ∘ Sum.inl)) =
        eval (p ∘ Sum.inl) (rawOwnerFrame (B:=B) g).det •
          (((rawOwnerFrame g).map (eval (p ∘ Sum.inl)))⁻¹ *
            (rawOwnerFrame src).map (eval (p ∘ Sum.inl))) := by
    rw [Matrix.map_mul, rawOwner_inv_numerator _ _ hg, Matrix.smul_mul]
  exact congrFun (congrFun hm i) j

theorem literalThirdNumerator_readback {G B C L : Type*} [Fintype C] [DecidableEq C]
    (p : ReceiverParams G B C L → ℂ) (g : G) (removed : C → Option L) (l : L) (r : C)
    (hg : eval p (literalThirdFrame (B:=B) g removed).det ≠ 0) :
    eval p (literalThirdNumerator g removed l r) =
      eval p (literalThirdFrame (B:=B) g removed).det *
        (((((literalThirdFrame (B:=B) g removed).map (eval p))⁻¹).mulVec
          (fun c => eval p (literalZ l c))) r) := by
  let M := literalThirdFrame (B:=B) g removed
  have hAdj : M.adjugate.map (eval p) = (M.map (eval p)).adjugate :=
    (eval p).map_adjugate _
  have hDet : eval p M.det = (M.map (eval p)).det := (eval p).map_det _
  have hScaled : M.adjugate.map (eval p) = eval p M.det • (M.map (eval p))⁻¹ := by
    rw [hAdj, Matrix.inv_def, Ring.inverse_eq_inv, ← hDet, smul_smul,
      mul_inv_cancel₀ hg, one_smul]
  change eval p (M.adjugate.mulVec (literalZ l) r) = _
  have he := RingHom.map_mulVec (eval p) M.adjugate (literalZ l)
  have er := he r
  rw [hScaled, Matrix.smul_mulVec] at er
  exact er

def literalOrdinaryNumerator {G B C L : Type*}
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (src g : G) (l : L) (removed : C → Option L) (k col : B) (t : C) :
    MvPolynomial (ReceiverParams G B C L) ℂ :=
  literalMiddleNumerator g src k col * literalThirdNumerator g removed l t

theorem literalOrdinaryNumerator_readback {G B C L : Type*}
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (p : ReceiverParams G B C L → ℂ) (src g : G) (l : L)
    (removed : C → Option L) (k col : B) (t : C)
    (hm : eval (p ∘ Sum.inl) (rawOwnerFrame (B:=B) g).det ≠ 0)
    (ht : eval p (literalThirdFrame (B:=B) g removed).det ≠ 0) :
    eval p (literalOrdinaryNumerator src g l removed k col t) =
      (eval (p ∘ Sum.inl) (rawOwnerFrame (B:=B) g).det *
        ((((rawOwnerFrame g).map (eval (p ∘ Sum.inl)))⁻¹ *
          (rawOwnerFrame src).map (eval (p ∘ Sum.inl))) k col)) *
      (eval p (literalThirdFrame (B:=B) g removed).det *
        (((((literalThirdFrame (B:=B) g removed).map (eval p))⁻¹).mulVec
          (fun c => eval p (literalZ l c))) t)) := by
  rw [literalOrdinaryNumerator, map_mul, literalMiddleNumerator_readback _ _ _ _ _ hm,
    literalThirdNumerator_readback _ _ _ _ _ ht]

end
end RectangularH3.FirstAxes.SixOne
