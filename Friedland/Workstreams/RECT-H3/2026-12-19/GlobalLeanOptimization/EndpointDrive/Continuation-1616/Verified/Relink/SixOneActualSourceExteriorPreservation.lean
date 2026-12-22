import SixOneActualExteriorPartition
import SixOneActualExteriorThirdLift
import SixOneSourceOnlyRawMinor
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module Function
noncomputable section

theorem actualD1_source_readback_after_exterior_completion {k s U : ℕ} (i : Fin 3) (side : Bool)
    (Q : (v : Fin 6) → (Fin (3*k+s) → ℂ) →ₗ[ℂ] (Fin (d1ActualK k s v) → ℂ))
    (Y Y' : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ (LinearMap.ker (Q v)))
    (z z' : ActualD1Label k s → Fin (2*(3*k+s)+U-1) → ℂ)
    (hY : Y' (actualD1EvenOwner i) = Y (actualD1EvenOwner i))
    (hz : ∀ l, l ∉ Set.range (actualD1ExteriorOtherEmbed k s
        (d1ActualPacketTarget (i,side)) (actualD1EvenOwner i)) → z' l=z l)
    (frame : let g := d1ActualPacketTarget (i,side)
      ((Fin (2*(3*k+s)+U-1) → ℂ) ⧸ SixOneThirdRemoved.removed
        (fun v => Set.range (actualD1RemovedEmbed k s v)) z g) ≃ₗ[ℂ]
          (Fin (d1ActualThirdWidth U g) → ℂ))
    {P N : Type*} [Fintype N]
    (ev : P → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (nb : P → N → Fin (d1ActualM k s (actualD1EvenOwner i))) (rate w : P → N → ℂ) :
    let u := actualD1EvenOwner i
    let g := d1ActualPacketTarget (i,side)
    let R := fun v => Set.range (actualD1RemovedEmbed k s v)
    let read y (j : Fin (d1ActualM k s u)) :=
      frame ((SixOneThirdRemoved.removed R z g).mkQ (y (actualD1SourceLabelEmbed k s i j)))
    sourceOnlyPhysicalMatrix (fun r j => Q g (Y' u j).val r) (read z') ev nb rate w =
      sourceOnlyPhysicalMatrix (fun r j => Q g (Y u j).val r) (read z) ev nb rate w := by
  dsimp only
  have hsource (j : Fin (d1ActualM k s (actualD1EvenOwner i))) :
      z' (actualD1SourceLabelEmbed k s i j) = z (actualD1SourceLabelEmbed k s i j) := by
    apply hz
    rintro ⟨d,hd⟩
    exact d.1.property.1 (congrArg Sigma.fst hd)
  simp only [hY,hsource]
end
end RectangularH3.FirstAxes.SixOne
