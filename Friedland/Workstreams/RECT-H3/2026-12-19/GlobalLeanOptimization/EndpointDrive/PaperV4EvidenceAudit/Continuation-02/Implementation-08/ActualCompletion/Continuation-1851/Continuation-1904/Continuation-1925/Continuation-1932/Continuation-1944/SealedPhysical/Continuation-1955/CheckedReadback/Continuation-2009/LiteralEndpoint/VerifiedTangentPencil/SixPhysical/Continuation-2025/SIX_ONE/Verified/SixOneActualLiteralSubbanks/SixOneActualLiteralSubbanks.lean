import SixOneActualReceiversOnePhysical
import SixOneActualPacketRates
import SixOneActualGlobalWeight
import SixOneActualD1BankOnto
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module MvPolynomial Function
noncomputable section

def actualD1PacketLiteral (g : Fin 6) : Fin 3 × Bool :=
  ![(1,false),(2,true),(2,false),(0,true),(0,false),(1,true)] g

abbrev ActualD1LiteralPacketSize (k s : ℕ) (g : Fin 6) :=
  Fin (if (actualD1PacketLiteral g).2 then d1ActualPA k s (actualD1PacketLiteral g).1
       else d1ActualPB k s (actualD1PacketLiteral g).1)

def actualD1LiteralDonor {k s : ℕ} (hk : 9 ≤ k) (g : Fin 6) :
    ActualD1LiteralPacketSize k s g ↪ ActualD1Label k s :=
  actualKinematicDonor hk (actualD1PacketLiteral g)

theorem actualD1LiteralDonor_target {k s : ℕ} (hk : 9 ≤ k)
    (a v : ∀ i : Fin 3, Fin (d1ActualPA k s i) → ℂ)
    (b : ∀ i : Fin 3, Fin (d1ActualPB k s i) → ℂ)
    (g : Fin 6) (j : ActualD1LiteralPacketSize k s g) :
    actualKinematicPacket hk a v b (actualD1LiteralDonor hk g j)=g :=
  (actualKinematicDonor_target hk a v b (actualD1PacketLiteral g) j).trans
    ((by decide : ∀ g : Fin 6, d1ActualPacketTarget (actualD1PacketLiteral g)=g) g)

set_option maxHeartbeats 800000 in
theorem actualD1_literal_subbanks_onto {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3)
    (a v : ∀ i : Fin 3, Fin (d1ActualPA k s i) → ℂ)
    (b : ∀ i : Fin 3, Fin (d1ActualPB k s i) → ℂ)
    (p : D1PhysicalVar k s U → ℂ)
    (Y : (g : Fin 6) → Basis (Fin (d1ActualM k s g)) ℂ
      (LinearMap.ker (rawOwnerProjection (p ∘ Sum.inl) g (actualD1OwnerRow hk g))))
    (frame : (g : Fin 6) → ResThird (fun u => Set.range (actualD1RemovedEmbed k s u))
      (fun l c => p (Sum.inr (Sum.inl (l,c)))) g ≃ₗ[ℂ] (Fin (d1ActualThirdWidth U g) → ℂ))
    (hraw : ∀ q : D1ReceiverPacket, Surjective
      (actualD1ReceiverCompletedFamily hk hs a v b p Y q (frame (d1ActualPacketTarget q))).mulVec) :
    let Q := fun g => rawOwnerProjection (p ∘ Sum.inl) g (actualD1OwnerRow hk g)
    let y : ActualD1Label k s → Fin (3*k+s) → ℂ := fun l => (Y l.1 l.2).val
    let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
    let R := fun g => Set.range (actualD1RemovedEmbed k s g)
    let M := limitPhysicalBank Q y z id (actualD1Neighbor k s) (actualKinematicShift hk a v b)
      (actualKinematicVelocity hk a v b) (actualKinematicSame hk a v b)
      (actualD1GuardWeight hk hs (p ∘ Sum.inl))
    ∀ g, Surjective (actualReceiverSubbank R z frame M
      (fun j => Function.Embedding.subtype (fun l => l ∉ R j))
      (actualD1LiteralDonor hk) (actualKinematicPacket hk a v b)
      (actualD1LiteralDonor_target hk a v b) g).mulVec := by
  classical
  dsimp only
  let x := p ∘ Sum.inl
  let z := fun l c => p (Sum.inr (Sum.inl (l,c)))
  let R := fun g => Set.range (actualD1RemovedEmbed k s g)
  let τ := actualKinematicPacket hk a v b
  let ld := actualD1LiteralDonor hk (k:=k) (s:=s)
  let shift := actualKinematicShift hk a v b
  let vel := actualKinematicVelocity hk a v b
  let same := actualKinematicSame hk a v b
  let w := actualD1GuardWeight hk hs x
  let Q := fun g => rawOwnerProjection x g (actualD1OwnerRow hk g)
  let y : ActualD1Label k s → Fin (3*k+s) → ℂ := fun l => (Y l.1 l.2).val
  let M := limitPhysicalBank Q y z id (actualD1Neighbor k s) shift vel same w
  let L (g : Fin 6) := actualReceiverSubbank R z frame M
    (fun j => Function.Embedding.subtype (fun l => l ∉ R j))
    ld τ (actualD1LiteralDonor_target hk a v b) g
  have close (i : Fin 3) (side : Bool)
      (ev : ActualD1LiteralPacketSize k s (d1ActualPacketTarget (i,side)) →
        Fin (d1ActualM k s (actualD1EvenOwner i)))
      (rate : ActualD1LiteralPacketSize k s (d1ActualPacketTarget (i,side)) →
        Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1) → ℂ)
      (hev : ∀ j, ld (d1ActualPacketTarget (i,side)) j=actualD1SourceLabelEmbed k s i (ev j))
      (hRate : ∀ d j, actualKinematicRate hk a v b
          (actualD1SourceLabelEmbed k s i (ev d)) (actualD1EvenNeighborIndex hk hs i j)
          (d1ActualPacketTarget (i,side)) = rate d j)
      (hM : let g := d1ActualPacketTarget (i,side)
        Surjective (actualD1CompletedPhysical hk hs i side ev rate p Y
          (fun l => frame g ((SixOneThirdRemoved.removed R z g).mkQ (z l)))
          (fun d j => eval x (actualD1LiteralRawWeight hk hs i (ev d) j))).mulVec) :
      Surjective (L (d1ActualPacketTarget (i,side))).mulVec := by
    apply actualD1_subbank_onto_of_readback i side
    have hEq := actualD1_subbank_readback hk hs i side p Y z shift vel same w R frame ld τ
      (actualD1LiteralDonor_target hk a v b) ev rate hev
    have hR := hEq (by
      dsimp only
      intro d j
      let g := d1ActualPacketTarget (i,side)
      have hcast (l : ActualD1Label k s) (h : l = actualD1SourceLabelEmbed k s i (ev d)) :
          actualKinematicRate hk a v b l (cast (congrArg (ActualD1Neighbor k s) h.symm)
            (actualD1EvenNeighborIndex hk hs i j)) g = rate d j ∧
          w l (cast (congrArg (ActualD1Neighbor k s) h.symm) (actualD1EvenNeighborIndex hk hs i j)) =
          eval x (actualD1LiteralRawWeight hk hs i (ev d) j) := by
        subst l
        refine ⟨hRate d j,?_⟩
        change actualD1GuardWeight hk hs x ⟨actualD1EvenOwner i,ev d⟩
          (actualD1EvenNeighborIndex hk hs i j) = _
        rw [actualD1GuardWeight_even,Equiv.symm_apply_apply]
      exact hcast (ld g d) (hev d))
    change Surjective ((L (d1ActualPacketTarget (i,side))).submatrix id
      (actualD1ExteriorColumnEquiv k s i side _)).mulVec
    rw [hR]
    exact hM
  change ∀ g, Surjective (L g).mulVec
  intro g
  have eqA (i : Fin 3) : Surjective (L (d1ActualA i)).mulVec := by
    fin_cases i
    all_goals
      first
      | exact close 0 true (fun d => (actualD1PhysicalPacketPartitionA hk 0) (Sum.inl d)) _
          (fun _ => rfl) (actualKinematicRate_A hk hs a v b 0) (hraw (0,true))
      | exact close 1 true (fun d => (actualD1PhysicalPacketPartitionA hk 1) (Sum.inl d)) _
          (fun _ => rfl) (actualKinematicRate_A hk hs a v b 1) (hraw (1,true))
      | exact close 2 true (fun d => (actualD1PhysicalPacketPartitionA hk 2) (Sum.inl d)) _
          (fun _ => rfl) (actualKinematicRate_A hk hs a v b 2) (hraw (2,true))
  have eqB (i : Fin 3) : Surjective (L (d1ActualB i)).mulVec := by
    fin_cases i
    all_goals
      first
      | exact close 0 false (fun d => (actualD1PhysicalPacketPartitionB hk 0) (Sum.inl d)) _
          (fun _ => rfl) (actualKinematicRate_B hk hs a v b 0) (hraw (0,false))
      | exact close 1 false (fun d => (actualD1PhysicalPacketPartitionB hk 1) (Sum.inl d)) _
          (fun _ => rfl) (actualKinematicRate_B hk hs a v b 1) (hraw (1,false))
      | exact close 2 false (fun d => (actualD1PhysicalPacketPartitionB hk 2) (Sum.inl d)) _
          (fun _ => rfl) (actualKinematicRate_B hk hs a v b 2) (hraw (2,false))
  obtain ⟨⟨i,side⟩,rfl⟩ := actualD1PacketReceiverEquiv.surjective g
  cases side
  · exact eqB i
  · exact eqA i
end
end RectangularH3.FirstAxes.SixOne
