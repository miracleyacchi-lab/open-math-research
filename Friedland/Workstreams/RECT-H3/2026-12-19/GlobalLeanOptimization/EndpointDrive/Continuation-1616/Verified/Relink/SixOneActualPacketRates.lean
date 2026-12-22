import SixOneActualPacketKinematics
import SixOneActualASourceRank
namespace RectangularH3.FirstAxes.SixOne
open Function
noncomputable section
variable {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3)
variable (a v : (i : Fin 3) → Fin (d1ActualPA k s i) → ℂ)
variable (b : (i : Fin 3) → Fin (d1ActualPB k s i) → ℂ)

private theorem datumTarget_sum {P F : Type*} (q : P ⊕ F)
    (a : P → ActualD1PacketDatum) (b : F → ActualD1PacketDatum) :
    (q.elim a b).target = q.elim (fun j => (a j).target) (fun j => (b j).target) := by
  cases q <;> rfl
private theorem datumNode_sum {P F : Type*} (q : P ⊕ F)
    (a : P → ActualD1PacketDatum) (b : F → ActualD1PacketDatum) :
    (q.elim a b).node = q.elim (fun j => (a j).node) (fun j => (b j).node) := by
  cases q <;> rfl
private theorem datumSpeed_sum {P F : Type*} (q : P ⊕ F)
    (a : P → ActualD1PacketDatum) (b : F → ActualD1PacketDatum) :
    (q.elim a b).speed = q.elim (fun j => (a j).speed) (fun j => (b j).speed) := by
  cases q <;> rfl

def actualKinematicRate (d : ActualD1Label k s) (j : ActualD1Neighbor k s d) (g : Fin 6) : ℂ :=
  if actualKinematicSame hk a v b ⟨d,j⟩ then
    (actualKinematicVelocity hk a v b (actualD1Neighbor k s d j) g - actualKinematicVelocity hk a v b d g) /
      (actualKinematicShift hk a v b (actualD1Neighbor k s d j) - actualKinematicShift hk a v b d) else 0

private theorem a_ne_b (i : Fin 3) : d1ActualA i ≠ d1ActualB i := by
  intro h
  have e : (i,true)=(i,false) := d1ActualPacketTarget_injective h
  cases congrArg Prod.snd e

theorem actualKinematicRate_A (i : Fin 3) (x : Fin (d1ActualPA k s i))
    (j : Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1)) :
    let p := actualD1PhysicalPacketPartitionA (s:=s) hk i
    let ev := fun d => p (Sum.inl d)
    let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
    actualKinematicRate hk a v b ⟨actualD1EvenOwner i,ev x⟩ (actualD1EvenNeighborIndex hk hs i j) (d1ActualA i) =
    actualSourceRate (fun l => (p.symm l).elim (fun _ => true) (fun _ => false)) ev nb
      (fun l => (p.symm l).elim (a i) (fun _ => 0)) (fun l => (p.symm l).elim (v i) (fun _ => 0)) x j := by
  dsimp only
  simp only [actualKinematicRate,actualKinematicSame,actualSamePacket,id_eq,actualKinematicPacket,
    actualKinematicVelocity,actualKinematicSpeed,actualKinematicShift,actualPacketVelocity,decide_eq_true_eq]
  have hNb : actualD1Neighbor k s ⟨actualD1EvenOwner i,(actualD1PhysicalPacketPartitionA (s:=s) hk i) (Sum.inl x)⟩
        (actualD1EvenNeighborIndex hk hs i j) =
      ⟨actualD1EvenOwner i, actualD1SourceOmission hk hs i
        ((actualD1PhysicalPacketPartitionA (s:=s) hk i) (Sum.inl x)) (some j)⟩ := rfl
  simp only [hNb,actualStitchedPacketDatum_even,actualEvenPacketDatum,datumTarget_sum,datumNode_sum,datumSpeed_sum]
  simpa only [actualPacketVelocity] using actualPartitionRate_left (actualD1PhysicalPacketPartitionA (s:=s) hk i)
    (d1ActualA i) (d1ActualB i) (a_ne_b i) (a i) (v i) (b i) (b i)
    (fun d j => actualD1SourceOmission hk hs i ((actualD1PhysicalPacketPartitionA (s:=s) hk i) (Sum.inl d)) (some j)) x j

theorem actualKinematicRate_B (i : Fin 3) (x : Fin (d1ActualPB k s i))
    (j : Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1)) :
    let p := actualD1PhysicalPacketPartitionB (s:=s) hk i
    let ev := fun d => p (Sum.inl d)
    let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
    actualKinematicRate hk a v b ⟨actualD1EvenOwner i,ev x⟩ (actualD1EvenNeighborIndex hk hs i j) (d1ActualB i) =
    actualSourceRate (fun l => (p.symm l).elim (fun _ => true) (fun _ => false)) ev nb
      (fun l => (p.symm l).elim (b i) (fun _ => 0)) (fun l => (p.symm l).elim (b i) (fun _ => 0)) x j := by
  dsimp only
  simp only [actualKinematicRate,actualKinematicSame,actualSamePacket,id_eq,actualKinematicPacket,
    actualKinematicVelocity,actualKinematicSpeed,actualKinematicShift,actualPacketVelocity,decide_eq_true_eq]
  have hNb : actualD1Neighbor k s ⟨actualD1EvenOwner i,(actualD1PhysicalPacketPartitionB (s:=s) hk i) (Sum.inl x)⟩
        (actualD1EvenNeighborIndex hk hs i j) =
      ⟨actualD1EvenOwner i, actualD1SourceOmission hk hs i
        ((actualD1PhysicalPacketPartitionB (s:=s) hk i) (Sum.inl x)) (some j)⟩ := rfl
  simp only [hNb,actualStitchedPacketDatum_even,actualEvenPacketDatum_B,datumTarget_sum,datumNode_sum,datumSpeed_sum]
  simpa only [actualPacketVelocity] using actualPartitionRate_left (actualD1PhysicalPacketPartitionB (s:=s) hk i)
    (d1ActualB i) (d1ActualA i) (a_ne_b i).symm (b i) (b i) (a i) (v i)
    (fun d j => actualD1SourceOmission hk hs i ((actualD1PhysicalPacketPartitionB (s:=s) hk i) (Sum.inl d)) (some j)) x j
end
end RectangularH3.FirstAxes.SixOne
