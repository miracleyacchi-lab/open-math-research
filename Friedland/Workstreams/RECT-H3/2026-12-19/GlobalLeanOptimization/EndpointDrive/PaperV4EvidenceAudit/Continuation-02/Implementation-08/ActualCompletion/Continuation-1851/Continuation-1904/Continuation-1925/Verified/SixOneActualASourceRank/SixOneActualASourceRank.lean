import SixOneSourceCompleteLiteralPacket
import SixOneActualACommonCauchy
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module
open scoped BigOperators
noncomputable section

def actualD1SourceOmission {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) (i : Fin 3)
    (l : Fin (d1ActualM k s (actualD1EvenOwner i))) :
    Option (Fin (ActualD1PivotN k s (actualD1EvenOwner i)+1)) ≃
      Fin (d1ActualM k s (actualD1EvenOwner i)) :=
  (actualD1EvenNeighborIndex hk hs i).optionCongr.trans
    (actualD1OmitEquiv k s (⟨actualD1EvenOwner i,l⟩ : ActualD1Label k s))

theorem actualD1SourceOmission_none {k s : ℕ} (hk : 9 ≤ k) (hs : s < 3) (i : Fin 3)
    (l : Fin (d1ActualM k s (actualD1EvenOwner i))) :
    actualD1SourceOmission hk hs i l none = l :=
  actualD1OmitEquiv_none k s ⟨actualD1EvenOwner i,l⟩

def d1ResidueMap {p t : ℕ} (ht : 0 < t) (j : Fin p) : Fin t :=
  ⟨j.val%t, Nat.mod_lt _ ht⟩

def d1ResidueFiber {p t : ℕ} (ht : 0 < t) (g : Fin t) :
    {j : Fin p // d1ResidueMap ht j = g} ≃ d1Group p t g where
  toFun j := ⟨j.val, congrArg Fin.val j.property⟩
  invFun j := ⟨j.val, Fin.ext j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem actualD1A_source_rank {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3)
    (node W : Fin (d1ActualPA k s i) → ℂ) (hn : Function.Injective node) (hW : ∀ j, W j ≠ 0) :
    let L := Fin (d1ActualM k s (actualD1EvenOwner i))
    let P := Fin (d1ActualPA k s i)
    let K := Fin (d1ActualK k s (d1ActualA i))
    let T := Fin (d1ActualThirdWidth U (d1ActualA i))
    let partition := actualD1PhysicalPacketPartitionA (s:=s) hk i
    let ev : P → L := fun d => partition (Sum.inl d)
    let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
    let ext := fun (f : P → ℂ) l => (partition.symm l).elim f (fun _ => 0)
    ∃ speed : P → ℂ, ∃ (Y : K → L → ℂ) (Z : L → T → ℂ),
      min (finrank ℂ (K × T → ℂ)) (d1ActualM k s (actualD1EvenOwner i) + d1ActualPA k s i) ≤
        finrank ℂ (LinearMap.range (sourceOnlyPhysicalMatrix Y Z ev nb
          (actualSourceRate (fun l => (partition.symm l).elim (fun _ => true) (fun _ => false))
            ev nb (ext node) (ext speed)) (fun d j => ext W (nb d j))).mulVecLin) := by
  classical
  dsimp only
  obtain ⟨axis,Y,speed,hd⟩ := actualD1A_common_Cauchy_witness hk hs hU i node W hn hW
  let ell := d1ActualThirdWidth U (d1ActualA i)
  have hpos : 0 < ell := by
    unfold ell d1ActualThirdWidth
    split_ifs <;> omega
  let group := d1ResidueMap (p:=d1ActualPA k s i) hpos
  let e t := Equiv.sumCongr (d1ResidueFiber (p:=d1ActualPA k s i) hpos t)
    (d1ResidueFiber (p:=d1ActualPA k s i) hpos t)
  let Q := actualD1PhysicalPacketPartitionA (s:=s) hk i
  have hm (t : Fin ell) :
      (d1ClusterMinor (fun j : {p // group p=t} => j.val)
        (fun i h => W h / (node h-node i.val)) speed (fun h c => Y h (axis t (e t c)))).det ≠ 0 := by
    have heq : d1ClusterMinor (fun j : {p // group p=t} => j.val)
        (fun i h => W h / (node h-node i.val)) speed (fun h c => Y h (axis t (e t c))) =
        (d1ClusterMinor (fun j : d1Group (d1ActualPA k s i) ell t => j.val)
          (fun i h => W h / (node h-node i.val)) speed (fun h c => Y h (axis t c))).submatrix (e t) (e t) := by
      ext r c
      cases r <;> rfl
    rw [heq,Matrix.det_submatrix_equiv_self]
    exact hd t
  obtain ⟨Y',Z',h⟩ := sourceOnly_complete_literal_packet Q
    (fun d => actualD1SourceOmission hk hs i (Q (Sum.inl d)))
    (fun _ => actualD1SourceOmission_none hk hs i _) node speed W group
    (fun t c => axis t (e t c)) Y hm
  refine ⟨speed,Y',Z',?_⟩
  have hcard : 2*d1ActualPA k s i + d1ActualPB k s i =
      d1ActualM k s (actualD1EvenOwner i) + d1ActualPA k s i := by
    have hs' := d1ActualSplit_counts k s hk i
    rw [actualD1EvenOwner_M]
    omega
  simp only [Fintype.card_fin,hcard] at h
  exact h
end
end RectangularH3.FirstAxes.SixOne
