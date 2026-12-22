import SixOneActualSourceStackOpen
import SixOneActualCompleteAllExterior
import SixOneActualEvaluatedRawFrames
import SixOneActualSourceExteriorPreservation
import SixOneActualRawSourceMinorRank
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module Function MvPolynomial
open scoped BigOperators
noncomputable section

theorem actualD1_same_raw_then_complete_exterior_with_frame {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3) (side : Bool) {P : Type} [Fintype P]
    (ev : P → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (rate : P → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ)
    (r : ℕ)
    (rows : Fin r ↪ Fin (d1ActualK k s (d1ActualPacketTarget (i,side))) ×
      Fin (d1ActualThirdWidth U (d1ActualPacketTarget (i,side))))
    (cols : Fin r ↪ Fin (d1ActualM k s (actualD1EvenOwner i)) ⊕ P)
    (hr : let g := d1ActualPacketTarget (i,side)
      min (d1ActualK k s g*d1ActualThirdWidth U g)
        (d1ActualM k s (actualD1EvenOwner i)+d1ActualInCount k s g) ≤ r)
    (hminor :
      let g := d1ActualPacketTarget (i,side)
      sourceSharedSubst g (actualD1ThirdFrameIndex hk hs hU g) (actualD1RemovedEmbed k s g)
        (actualD1SourceLabelEmbed k s i)
        ((actualD1SourceOnlyRawMatrix hk hs i g ev rate).submatrix rows cols).det ≠ 0) :
    let g := d1ActualPacketTarget (i,side)
    let u := actualD1EvenOwner i
    let rm := actualD1RemovedEmbed k s g
    let E := actualD1ThirdFrameIndex hk hs hU g
    let R := fun v => Set.range (actualD1RemovedEmbed k s v)
    let orig := actualD1ExteriorOtherEmbed k s g u
    ∃ p : SourceSharedVar (Fin 6) (Fin (3*k+s)) (ActualD1Label k s) (Fin (2*(3*k+s)+U-1)) → ℂ,
      let x := p ∘ Sum.inl
      let Q := fun v => rawOwnerProjection x v (actualD1OwnerRow hk v)
      let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
      let F := (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).map (eval p)
      (eval p (sourceSharedSubst g E rm (actualD1SourceLabelEmbed k s i)
        ((actualD1SourceOnlyRawMatrix hk hs i g ev rate).submatrix rows cols).det) ≠ 0) ∧
      (∀ v, MvPolynomial.eval x (rawOwnerFrame (B:=Fin (3*k+s)) v).det ≠ 0) ∧
      MvPolynomial.eval p (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).det ≠ 0 ∧
      (∀ d : ActualD1OtherDonor g u, Surjective ((Q g).domRestrict (LinearMap.ker (Q d.val)))) ∧
      ∃ (Y' : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ (LinearMap.ker (Q v)))
        (z' : ActualD1Label k s → Fin (2*(3*k+s)+U-1) → ℂ)
        (frame : ((Fin (2*(3*k+s)+U-1) → ℂ) ⧸ SixOneThirdRemoved.removed R z g) ≃ₗ[ℂ]
          (Fin (d1ActualThirdWidth U g) → ℂ)),
        (∀ v t, frame ((SixOneThirdRemoved.removed R z g).mkQ v) t = (F⁻¹.mulVec v) (E.symm (Sum.inr t))) ∧
        (∀ j, (Y' u j).val = ((rawOwnerFrame u).map (eval x)).col
          (actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s))) ∧
        (∀ l, l ∉ Set.range orig → z' l=z l) ∧
        SixOneThirdRemoved.removed R z' g = SixOneThirdRemoved.removed R z g ∧
        Surjective (Matrix.fromCols
          (sourceOnlyPhysicalMatrix (fun k' j => Q g (Y' u j).val k')
            (fun j t => frame ((SixOneThirdRemoved.removed R z g).mkQ
              (z' (actualD1SourceLabelEmbed k s i j))) t)
            ev (fun d j => actualD1SourceOmission hk hs i (ev d) (some j)) rate
            (fun d j => eval x (actualD1LiteralRawWeight hk hs i (ev d) j)))
          (Matrix.of fun q j => Q g (Y' j.1.val j.2).val q.1 *
            frame ((SixOneThirdRemoved.removed R z g).mkQ (z' (orig j))) q.2)).mulVec := by
  classical
  dsimp only
  let g := d1ActualPacketTarget (i,side)
  let u := actualD1EvenOwner i
  let rm := actualD1RemovedEmbed k s g
  let E := actualD1ThirdFrameIndex hk hs hU g
  let R := fun v => Set.range (actualD1RemovedEmbed k s v)
  let orig := actualD1ExteriorOtherEmbed k s g u
  let D := sourceSharedSubst g E rm (actualD1SourceLabelEmbed k s i)
    ((actualD1SourceOnlyRawMatrix hk hs i g ev rate).submatrix rows cols).det
  obtain ⟨p,hDp,hT,hO,hS⟩ := actualD1_source_minor_on_literal_frame_open hk hs hU i side D hminor
  let x := p ∘ Sum.inl
  let Q := fun v => rawOwnerProjection x v (actualD1OwnerRow hk v)
  let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
  have hb (v : Fin 6) : ∃ Y : Basis (Fin (d1ActualM k s v)) ℂ (LinearMap.ker (Q v)),
      ∀ j, (Y j).val = ((rawOwnerFrame v).map (eval x)).col
        (actualD1OwnerMarkPos hk (⟨v,j⟩ : ActualD1Label k s)) := by
    let F := (rawOwnerFrame v).map (eval x)
    have hF : F.det ≠ 0 := by
      change ((rawOwnerFrame v).map (eval x)).det ≠ 0
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hO v
    exact physicalKernelBasis_from_matrix_layout F hF (actualD1OwnerIndex hk v)
  choose Y hY using hb
  obtain ⟨frame,hframe⟩ := sourceSharedActualThird_quotient p g E rm hT
  let M := sourceOnlyPhysicalMatrix (fun k' j => Q g (Y u j).val k')
    (fun j t => frame ((SixOneThirdRemoved.removed R z g).mkQ
      (z (actualD1SourceLabelEmbed k s i j))) t)
    ev (fun d j => actualD1SourceOmission hk hs i (ev d) (some j)) rate
    (fun d j => eval x (actualD1LiteralRawWeight hk hs i (ev d) j))
  have hRank : r ≤ finrank ℂ (LinearMap.range M.mulVecLin) := by
    have h := actualD1_raw_source_minor_rank hk hs hU i side ev rate r rows cols p (hO g) hT hDp
    let F := (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E rm).map (eval p)
    let y₁ := fun (k' : Fin (d1ActualK k s g)) (j : Fin (d1ActualM k s u)) =>
      Q g (((rawOwnerFrame u).map (eval x)).col
        (actualD1OwnerMarkPos hk (⟨u,j⟩ : ActualD1Label k s))) k'
    let z₁ := fun (j : Fin (d1ActualM k s u)) (t : Fin (d1ActualThirdWidth U g)) =>
      (F⁻¹.mulVec (z (actualD1SourceLabelEmbed k s i j))) (E.symm (Sum.inr t))
    let y₀ := fun (k' : Fin (d1ActualK k s g)) (j : Fin (d1ActualM k s u)) => Q g (Y u j).val k'
    let z₀ := fun (j : Fin (d1ActualM k s u)) (t : Fin (d1ActualThirdWidth U g)) =>
      frame ((SixOneThirdRemoved.removed R z g).mkQ (z (actualD1SourceLabelEmbed k s i j))) t
    have heY : y₀ = y₁ := funext fun k' => funext fun j => congrArg (fun v => Q g v k') (hY u j)
    have heZ : z₀ = z₁ := funext fun j => funext fun t => hframe (z (actualD1SourceLabelEmbed k s i j)) t
    let M₁ (y : Fin (d1ActualK k s g) → Fin (d1ActualM k s u) → ℂ)
        (zz : Fin (d1ActualM k s u) → Fin (d1ActualThirdWidth U g) → ℂ) :=
      sourceOnlyPhysicalMatrix y zz ev
        (fun d j => actualD1SourceOmission hk hs i (ev d) (some j)) rate
        (fun d j => eval x (actualD1LiteralRawWeight hk hs i (ev d) j))
    have heM : M = M₁ y₁ z₁ := (show M₁ y₀ z₀ = M₁ y₁ z₁ from congrArg₂ M₁ heY heZ)
    rw [heM]
    exact h
  obtain ⟨Y',z',hY',hz',hrem,hSurj⟩ := actualD1_complete_all_exterior hk hs hU i side Q Y z
    frame M hS (hr.trans hRank)
  refine ⟨p,hDp,hO,hT,hS,Y',z',frame,hframe,?_,hz',hrem,?_⟩
  · intro j
    rw [hY']
    exact hY u j
  · rw [actualD1_source_readback_after_exterior_completion i side Q Y Y' z z'
      hY' hz' frame]
    exact hSurj
end
end RectangularH3.FirstAxes.SixOne
