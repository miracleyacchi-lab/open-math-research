import SixOneActualAllExteriorRawWitness
import SixOneActualSameRawExteriorFrame
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module MvPolynomial Function
open scoped BigOperators
noncomputable section

theorem actualD1_full_raw_of_source_minor {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3) (side : Bool) {P : Type} [Fintype P] [DecidableEq P]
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
    ∃ p : D1PhysicalVar k s U → ℂ,
      Surjective ((actualD1AllExteriorNumerator hk hs hU i side ev rate).map (eval p)).mulVec := by
  classical
  obtain ⟨p,_,hO,hT,_,Y,z,frame,hFrame,hY,hz,_,hFull⟩ :=
    actualD1_same_raw_then_complete_exterior_with_frame hk hs hU i side ev rate r rows cols hr hminor
  let g := d1ActualPacketTarget (i,side)
  let u := actualD1EvenOwner i
  have hz' : ∀ l ∈ Set.range (actualD1RemovedEmbed k s g), ∀ c,
      z l c = p (Sum.inr (Sum.inl (l,c))) := by
    intro l hl c
    have hnot : l ∉ Set.range (actualD1ExteriorOtherEmbed k s g u) := by
      rintro ⟨j,rfl⟩
      exact actualD1ExteriorOther_not_removed k s g u j hl
    exact congrFun (hz l hnot) c
  apply actualD1_all_exterior_raw_witness hk hs hU i side ev rate p hO hT Y hY z hz'
  let R := fun v => Set.range (actualD1RemovedEmbed k s v)
  let E := actualD1ThirdFrameIndex hk hs hU g
  let F := (sourceSharedThirdFrame (B:=Fin (3*k+s)) g E (actualD1RemovedEmbed k s g)).map (eval p)
  let K := Fin (d1ActualK k s g)
  let T := Fin (d1ActualThirdWidth U g)
  let L := Fin (d1ActualM k s u)
  let J := ActualD1ExteriorOther k s g u
  let Q := rawOwnerProjection (p ∘ Sum.inl) g (actualD1OwnerRow hk g)
  let A (Z : ActualD1Label k s → T → ℂ) :=
    Matrix.fromCols
      (sourceOnlyPhysicalMatrix (fun r j => Q (Y u j).val r)
        (fun j : L => Z (actualD1SourceLabelEmbed k s i j)) ev
        (fun d j => actualD1SourceOmission hk hs i (ev d) (some j)) rate
        (fun d j => eval (p ∘ Sum.inl) (actualD1LiteralRawWeight hk hs i (ev d) j)))
      (Matrix.of fun (r : K × T) (j : J) => Q (Y j.1.val j.2).val r.1 *
        Z (actualD1ExteriorOtherEmbed k s g u j) r.2)
  let Z (l : ActualD1Label k s) (t : T) := (F⁻¹.mulVec (z l)) (E.symm (Sum.inr t))
  let Z₀ (l : ActualD1Label k s) (t : T) :=
    frame ((SixOneThirdRemoved.removed R (fun l c => p (Sum.inr (Sum.inl (l,c)))) g).mkQ (z l)) t
  have he : Z₀ = Z := funext fun l => funext fun t => hFrame (z l) t
  change Surjective (A Z).mulVec
  rw [← he]
  exact hFull
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1_full_raw_of_source_minor
