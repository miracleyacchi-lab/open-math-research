import SixOneActualAllExteriorEval
import SixOneActualEvaluatedRawFrames
import SixOneActualCompletedPhysical
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module MvPolynomial Function
open scoped BigOperators
noncomputable section

theorem actualD1_raw_receiver_to_completed_physical {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U=6 ∨ U=7) (i : Fin 3) (side : Bool)
    {P : Type} [Fintype P]
    (ev : P → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (rate : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ)
    (p : D1PhysicalVar k s U → ℂ)
    (hO : eval (p ∘ Sum.inl) (rawOwnerFrame (B:=Fin (3*k+s))
      (d1ActualPacketTarget (i,side))).det ≠ 0)
    (hT : eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) (d1ActualPacketTarget (i,side))
      (actualD1ThirdFrameIndex hk hs hU (d1ActualPacketTarget (i,side)))
      (actualD1RemovedEmbed k s (d1ActualPacketTarget (i,side)))).det ≠ 0)
    (Y : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ
      (LinearMap.ker (rawOwnerProjection (p ∘ Sum.inl) v (actualD1OwnerRow hk v))))
    (hY : ∀ v j, (Y v j).val = ((rawOwnerFrame v).map (eval (p ∘ Sum.inl))).col
      (actualD1OwnerMarkPos hk (⟨v,j⟩ : ActualD1Label k s)))
    (hRank : Surjective ((actualD1AllExteriorNumerator hk hs hU i side ev rate).map (eval p)).mulVec) :
    let g := d1ActualPacketTarget (i,side)
    let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
    let R := fun v => Set.range (actualD1RemovedEmbed k s v)
    ∃ frame : ((Fin (2*(3*k+s)+U-1) → ℂ) ⧸ SixOneThirdRemoved.removed R z g) ≃ₗ[ℂ]
        (Fin (d1ActualThirdWidth U g) → ℂ),
      Surjective (actualD1CompletedPhysical hk hs i side ev rate p Y
        (fun l => frame ((SixOneThirdRemoved.removed R z g).mkQ (z l)))
        (fun d j => eval (p ∘ Sum.inl) (actualD1LiteralRawWeight hk hs i (ev d) j))).mulVec := by
  classical
  dsimp only
  let g := d1ActualPacketTarget (i,side)
  let u := actualD1EvenOwner i
  let x := p ∘ Sum.inl
  let E := actualD1ThirdFrameIndex hk hs hU g
  let rm := actualD1RemovedEmbed k s g
  let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
  let R := fun v => Set.range (actualD1RemovedEmbed k s v)
  let Q := rawOwnerProjection x g (actualD1OwnerRow hk g)
  obtain ⟨frame,hframe⟩ := sourceSharedActualThird_quotient p g E rm hT
  let Z (l : ActualD1Label k s) (t : Fin (d1ActualThirdWidth U g)) :=
    frame ((SixOneThirdRemoved.removed R z g).mkQ (z l)) t
  let A := actualD1CompletedPhysical hk hs i side ev rate p Y Z
    (fun d j => eval x (actualD1LiteralRawWeight hk hs i (ev d) j))
  have hMid (d : Fin 6) (j : Fin (d1ActualM k s d)) (r : Fin (d1ActualK k s g)) :
      ((((rawOwnerFrame g).map (eval x))⁻¹ * (rawOwnerFrame d).map (eval x)) :
        Matrix (Fin (3*k+s)) (Fin (3*k+s)) ℂ) (actualD1OwnerRow hk g r)
        (actualD1OwnerMarkPos hk (⟨d,j⟩ : ActualD1Label k s)) = Q (Y d j).val r := by
    change Q (((rawOwnerFrame d).map (eval x)).col (actualD1OwnerMarkPos hk (⟨d,j⟩ : ActualD1Label k s))) r = _
    rw [hY]
  let a := eval x (rawOwnerFrame (B:=Fin (3*k+s)) g).det
  let b := eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).det
  have hRaw : (actualD1AllExteriorNumerator hk hs hU i side ev rate).map (eval p) = (a*b) • A := by
    refine (actualD1AllExteriorNumerator_eval hk hs hU i side ev rate p hO hT).trans ?_
    apply congrArg (fun M => (a*b) • M)
    unfold A actualD1CompletedPhysical
    apply congrArg₂ Matrix.fromCols
    · congr 1
      · funext r j
        exact hMid u j r
      · funext j t
        exact (hframe (z (actualD1SourceLabelEmbed k s i j)) t).symm
    · ext r j
      exact congrArg₂ (· * ·) (hMid j.1.val j.2 r.1)
        (hframe (z (actualD1ExteriorOtherEmbed k s g u j)) r.2).symm
  refine ⟨frame,?_⟩
  change Surjective A.mulVec
  rw [hRaw] at hRank
  intro t
  obtain ⟨v,hv⟩ := hRank ((a*b) • t)
  rw [Matrix.smul_mulVec] at hv
  exact ⟨v, (smul_right_injective _ (mul_ne_zero hO hT)) hv⟩
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1_raw_receiver_to_completed_physical
