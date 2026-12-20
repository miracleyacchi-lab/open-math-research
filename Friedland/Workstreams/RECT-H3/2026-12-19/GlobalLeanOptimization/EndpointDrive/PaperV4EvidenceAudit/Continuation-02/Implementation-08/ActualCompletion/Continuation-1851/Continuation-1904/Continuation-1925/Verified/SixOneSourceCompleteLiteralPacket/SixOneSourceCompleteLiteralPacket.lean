import SixOneActualSourceRankFromPacket
import SixOneActualSourcePacketRate
import SixOneSourceOmittedPacketRow
import SixOneSourcePacketRank
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module
open scoped BigOperators
noncomputable section

theorem sourceOnly_complete_literal_packet
    {I T L P N F : Type*} [Fintype I] [Fintype T] [DecidableEq T] [Fintype L]
    [Fintype P] [DecidableEq P] [Fintype N] [Fintype F]
    (partition : P ⊕ F ≃ L) (e : P → Option N ≃ L)
    (hskip : ∀ d, e d none = partition (Sum.inl d))
    (node speed : P → ℂ) (W : P → ℂ) (group : P → T)
    (axis : (t : T) → ({p // group p=t} ⊕ {p // group p=t}) → I)
    (Y₀ : P → I → ℂ)
    (hminor : ∀ t, (d1ClusterMinor (fun j : {p // group p=t} => j.val)
      (fun i h => W h / (node h-node i.val)) speed (fun h c => Y₀ h (axis t c))).det ≠ 0) :
    let ev := fun d => partition (Sum.inl d)
    let nb := fun d j => e d (some j)
    let extend := fun (f : P → ℂ) l => (partition.symm l).elim f (fun _ => 0)
    let rate := actualSourceRate (fun l => (partition.symm l).elim (fun _ => true) (fun _ => false))
      ev nb (extend node) (extend speed)
    let w := fun d j => extend W (nb d j)
    ∃ (Y : I → L → ℂ) (Z : L → T → ℂ),
      min (finrank ℂ (I × T → ℂ)) (2 * Fintype.card P + Fintype.card F) ≤
        finrank ℂ (LinearMap.range (sourceOnlyPhysicalMatrix Y Z ev nb rate w).mulVecLin) := by
  classical
  let ev d := partition (Sum.inl d)
  let nb d j := e d (some j)
  let ext (f : P → ℂ) l := (partition.symm l).elim f (fun _ => 0)
  let rate := actualSourceRate (fun l => (partition.symm l).elim (fun _ => true) (fun _ => false))
    ev nb (ext node) (ext speed)
  let w d j := ext W (nb d j)
  let Y i l := (partition.symm l).elim (fun p => Y₀ p i) (fun _ => 0)
  let Z (l : L) : T → ℂ := (partition.symm l).elim (fun p => Pi.single (group p) (1:ℂ)) (fun _ => 0)
  have hz (d : P) : Z (ev d) = Pi.single (group d) 1 := by simp [Z,ev]
  have hy (d : P) (i : I) : Y i (ev d) = Y₀ d i := by simp [Y,ev]
  have hx (f : P → ℂ) (d : P) : ext f (ev d) = f d := by simp [ext,ev]
  have hm (d : P) (i : I) : (∑ j, Y i (nb d j) * rate d j * w d j) =
      ∑ h, (W h / (node h-node d)) * (speed h-speed d) * Y i (ev h) := by
    have hext : (∑ h, (W h / (ext node (ev h)-ext node (ev d))) *
      (ext speed (ev h)-ext speed (ev d)) * Y i (ev h)) =
      ∑ h, (W h / (node h-node d)) * (speed h-speed d) * Y i (ev h) := by simp only [hx]
    rw [← hext]
    rw [← sourceOnly_omitted_packet_row partition d (e d) (hskip d) Y (ext node) (ext speed) W i]
    apply Finset.sum_congr rfl
    intro j _
    unfold rate actualSourceRate w ext nb ev
    cases hh : partition.symm (e d (some j)) <;> simp [hh]
  have hr := sourceOnly_packet_rank_of_Cauchy_rows ev nb rate w Y Z group axis
    node W speed hz hm (by simpa only [hy] using hminor)
  obtain ⟨Y',Z',_,_,h⟩ := actualSourceOnly_rank_from_active_packet partition nb rate w Y Z
    (fun d j hj => actualSourceRate_off partition nb (ext node) (ext speed) d j hj)
  rw [hr] at h
  exact ⟨Y',Z',h⟩
end
end RectangularH3.FirstAxes.SixOne
