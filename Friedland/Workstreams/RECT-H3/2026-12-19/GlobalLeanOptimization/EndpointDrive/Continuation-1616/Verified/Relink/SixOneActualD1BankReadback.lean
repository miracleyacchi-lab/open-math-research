import SixOneActualCompletedPhysical
import SixOneActualLimitDisjointRank
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module MvPolynomial Function
open scoped BigOperators
noncomputable section

def actualD1ExteriorColumnEquiv (k s : ℕ) (i : Fin 3) (side : Bool) (P : Type) :
    ((Fin (d1ActualM k s (actualD1EvenOwner i)) ⊕ P) ⊕
      ActualD1ExteriorOther k s (d1ActualPacketTarget (i,side)) (actualD1EvenOwner i)) ≃
    ActualD1Exterior k s (d1ActualPacketTarget (i,side)) ⊕ P :=
  (Equiv.sumAssoc _ _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        (Equiv.sumCongr (actualD1ExteriorPartition k s i side) (Equiv.refl P))))

set_option maxHeartbeats 400000 in
theorem actualD1_subbank_readback {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (i : Fin 3) (side : Bool)
    (p : D1PhysicalVar k s U → ℂ)
    (Y : (v : Fin 6) → Basis (Fin (d1ActualM k s v)) ℂ
      (LinearMap.ker (rawOwnerProjection (p ∘ Sum.inl) v (actualD1OwnerRow hk v))))
    (z : ActualD1Label k s → Fin (2*(3*k+s)+U-1) → ℂ)
    (shift : ActualD1Label k s → ℂ) (vel : ActualD1Label k s → Fin 6 → ℂ)
    (same : (Sigma (ActualD1Neighbor k s)) → Bool)
    (w : (d : ActualD1Label k s) → ActualD1Neighbor k s d → ℂ)
    (R : Fin 6 → Set (ActualD1Label k s))
    (frame : (g : Fin 6) → ResThird R z g ≃ₗ[ℂ] (Fin (d1ActualThirdWidth U g) → ℂ))
    {P : Fin 6 → Type} (ld : (g : Fin 6) → P g ↪ ActualD1Label k s)
    (τ : ActualD1Label k s → Fin 6) (hτ : ∀ g j, τ (ld g j)=g)
    (ev : P (d1ActualPacketTarget (i,side)) → Fin (d1ActualM k s (actualD1EvenOwner i)))
    (rate : P (d1ActualPacketTarget (i,side)) → Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ)
    (hev : ∀ j, ld (d1ActualPacketTarget (i,side)) j = actualD1SourceLabelEmbed k s i (ev j))
    (hrate : let g := d1ActualPacketTarget (i,side)
      ∀ d j, let l := ld g d
      let j' : ActualD1Neighbor k s l :=
        cast (congrArg (ActualD1Neighbor k s) (hev d).symm) (actualD1EvenNeighborIndex hk hs i j)
      (if same ⟨l,j'⟩ then (vel (actualD1Neighbor k s l j') g - vel l g) /
        (shift (actualD1Neighbor k s l j') - shift l) else 0) = rate d j ∧
      w l j' = eval (p ∘ Sum.inl) (actualD1LiteralRawWeight hk hs i (ev d) j)) :
    let g := d1ActualPacketTarget (i,side)
    let Q := fun v => rawOwnerProjection (p ∘ Sum.inl) v (actualD1OwnerRow hk v)
    let y : ActualD1Label k s → Fin (3*k+s) → ℂ := fun l => (Y l.1 l.2).val
    let Z := fun l t => frame g ((SixOneThirdRemoved.removed R z g).mkQ (z l)) t
    let la := fun v => (Function.Embedding.subtype (fun l =>
      l ∉ Set.range (actualD1RemovedEmbed k s v)))
    (actualReceiverSubbank R z frame
      (limitPhysicalBank Q y z id (actualD1Neighbor k s) shift vel same w) la ld τ hτ g).submatrix id
        (actualD1ExteriorColumnEquiv k s i side (P g)) =
      actualD1CompletedPhysical hk hs i side ev rate p Y Z
        (fun d j => eval (p ∘ Sum.inl) (actualD1LiteralRawWeight hk hs i (ev d) j)) := by
  classical
  dsimp only
  let g := d1ActualPacketTarget (i,side)
  let u := actualD1EvenOwner i
  let Q := fun v => rawOwnerProjection (p ∘ Sum.inl) v (actualD1OwnerRow hk v)
  let y : ActualD1Label k s → Fin (3*k+s) → ℂ := fun l => (Y l.1 l.2).val
  let Z := fun l (t : Fin (d1ActualThirdWidth U g)) =>
    frame g ((SixOneThirdRemoved.removed R z g).mkQ (z l)) t
  have hnormal (l : ActualD1Label k s) (r : Fin (d1ActualK k s g)) (t : Fin (d1ActualThirdWidth U g)) :
      limitFrameBank R z frame (limitPhysicalBank Q y z id (actualD1Neighbor k s) shift vel same w)
        ⟨g,(r,t)⟩ (Sum.inl (Sum.inl (l,g))) = Q g (y l) r * Z l t := by
    change frame g (actualThirdQ R z ((actualSixOneO Q y z).col (Sum.inl (l,g))) ⟨g,r⟩) t = _
    rw [actualLimitOrdinaryA_third_row,if_pos rfl]
    change frame g (Q g (y l) r • (SixOneThirdRemoved.removed R z g).mkQ (z l)) t = _
    rw [map_smul]
    rfl
  have hmiddle (d : P g) (r : Fin (d1ActualK k s g)) :
      limitMiddle Q y id (actualD1Neighbor k s) shift vel same w (ld g d) g r =
        ∑ j, Q g (Y u (actualD1SourceOmission hk hs i (ev d) (some j))).val r *
          rate d j * eval (p ∘ Sum.inl) (actualD1LiteralRawWeight hk hs i (ev d) j) := by
    let e := (actualD1EvenNeighborIndex hk hs i).trans (Equiv.cast
      (congrArg (ActualD1Neighbor k s) (hev d).symm))
    unfold limitMiddle
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    have ha : (if same ⟨ld g d,e j⟩ then
        (vel (actualD1Neighbor k s (ld g d) (e j)) g - vel (ld g d) g) /
          (shift (actualD1Neighbor k s (ld g d) (e j)) - shift (ld g d)) else 0) =
        rate d j := (hrate d j).1
    have hw : w (ld g d) (e j) =
        eval (p ∘ Sum.inl) (actualD1LiteralRawWeight hk hs i (ev d) j) := (hrate d j).2
    rw [show id (ld g d) = ld g d from rfl,ha,hw]
    have hn : actualD1Neighbor k s (ld g d) (e j) =
        actualD1SourceLabelEmbed k s i (actualD1SourceOmission hk hs i (ev d) (some j)) := by
      have hh (v l : ActualD1Label k s) (h : l = v) (j' : ActualD1Neighbor k s v) :
          actualD1Neighbor k s l (cast (congrArg (ActualD1Neighbor k s) h.symm) j') =
          actualD1Neighbor k s v j' := by
        subst l
        rfl
      exact hh _ _ (hev d) (actualD1EvenNeighborIndex hk hs i j)
    rw [hn]
    rfl
  ext ⟨r,t⟩ col
  rcases col with (l|d)|l
  · exact hnormal (actualD1SourceLabelEmbed k s i l) r t
  · change frame g (actualThirdQ R z (((actualLimitBC Q y z id (actualD1Neighbor k s)
        shift vel same) * literalKernelWeights w).col (ld g d)) ⟨g,r⟩) t = _
    rw [actualLimitBC_third_row]
    change frame g (limitMiddle Q y id (actualD1Neighbor k s) shift vel same w (ld g d) g r •
      (SixOneThirdRemoved.removed R z g).mkQ (z (ld g d))) t = _
    rw [map_smul,hmiddle,hev d]
    rfl
  · exact hnormal (actualD1ExteriorOtherEmbed k s g u l) r t
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1_subbank_readback
