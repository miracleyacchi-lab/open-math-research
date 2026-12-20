import SixOneActualSourceRawMinorWitness
import SixOneSourceChooseLiteralMinor
import SixOneSourceOnlyKeepMinorOnto
import SixOneActualPacketWeight
import SixOneSourceSharedSubst
import SixOneD1SourceLabels
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module MvPolynomial Function
open scoped BigOperators
noncomputable section

theorem rawPacketExtend_sum_zero {P F J : Type*} [Fintype P] [Fintype F] [Fintype J]
    (Q : P ⊕ F ≃ J) (W : P → ℂ) (hW : ∑ j,W j=0) :
    (∑ j : J, (Q.symm j).elim W (fun _ => 0)) = 0 := by
  classical
  rw [← Q.sum_comp,Fintype.sum_sum_type]
  simp [hW]

theorem rawPacketExtend_ne_zero {P F J : Type*}
    (Q : P ⊕ F ≃ J) (W : P → ℂ) (j : P) (hW : W j ≠ 0) :
    (fun l : J => (Q.symm l).elim W (fun _ => 0)) ≠ 0 := by
  intro h
  have he := congrFun h (Q (Sum.inl j))
  exact hW (by simpa using he)

theorem actualD1A_source_nonzero_shared {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3) :
    let g := d1ActualA i
    let u := actualD1EvenOwner i
    let L := Fin (d1ActualM k s u)
    let P := Fin (d1ActualPA k s i)
    let K := Fin (d1ActualK k s g)
    let T := Fin (d1ActualThirdWidth U g)
    let n := min (finrank ℂ (K × T → ℂ)) (d1ActualM k s u+d1ActualPA k s i)
    let Q := actualD1PhysicalPacketPartitionA (s:=s) hk i
    let ev : P → L := fun d => Q (Sum.inl d)
    let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
    let ext := fun (f : P → ℂ) l => (Q.symm l).elim f (fun _ => 0)
    ∃ (node speed : P → ℂ), Injective node ∧
      ∃ (rows : Fin n ↪ K × T) (cols : Fin n ↪ L ⊕ P),
        let rate := actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
          ev nb (ext node) (ext speed)
        sourceSharedSubst g (actualD1ThirdFrameIndex hk hs hU g)
          (actualD1RemovedEmbed k s g) (actualD1SourceLabelEmbed k s i)
          ((Matrix.submatrix (actualD1SourceOnlyRawMatrix hk hs i g ev rate) rows cols).det) ≠ 0 := by
  classical
  dsimp only
  let u := actualD1EvenOwner i
  let g := d1ActualA i
  let P := Fin (d1ActualPA k s i)
  let L := Fin (d1ActualM k s u)
  let K := Fin (d1ActualK k s g)
  let T := Fin (d1ActualThirdWidth U g)
  let n := min (finrank ℂ (K × T → ℂ)) (d1ActualM k s u+d1ActualPA k s i)
  let Q := actualD1PhysicalPacketPartitionA (s:=s) hk i
  let ev (d : P) := Q (Sum.inl d)
  let nb d j := actualD1SourceOmission hk hs i (ev d) (some j)
  let ext (f : P → ℂ) l := (Q.symm l).elim f (fun _ => 0)
  have hp : 2 ≤ d1ActualPA k s i := (d1OddRoster_actual hk hs hU i).2.1
  let ea := finCongr (show d1ActualPA k s i - 1 + 1 = d1ActualPA k s i by omega)
  let W : P → ℂ := actualPacketWeight ea.toEmbedding
  have hWs : ∑ j,W j=0 := actualPacketWeight_sum_zero _
  have hW (j : P) : W j ≠ 0 := by
    obtain ⟨j',rfl⟩ := ea.surjective j
    exact actualPacketWeight_nonzero_on _ (by omega) j'
  let node (j : P) : ℂ := (j.val : ℂ)
  have hn : Injective node := by
    intro x y h
    apply Fin.ext
    change (x.val : ℂ) = (y.val : ℂ) at h
    exact_mod_cast h
  obtain ⟨speed,Y,Z,h⟩ := actualD1A_source_rank hk hs hU i node W hn hW
  let rate := actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
    ev nb (ext node) (ext speed)
  let w d j := ext W (nb d j)
  have hrank : n ≤ (sourceOnlyPhysicalMatrix Y Z ev nb rate w).rank := h
  obtain ⟨rows,cols,hdet⟩ := sourceOnly_choose_literal_minor _ n hrank
  have hcap : Fintype.card K ≤ Fintype.card L := by
    simpa only [K,L,Fintype.card_fin] using d1ActualExterior_capacity (s:=s) hk u g
  obtain ⟨Y',hY',hYonto⟩ := sourceOnly_keep_minor_and_onto Z ev nb rate w rows cols hcap Y hdet
  have hw₁ : ext W ≠ 0 := rawPacketExtend_ne_zero Q W (⟨0,by omega⟩ : P) (hW _)
  have hw₂ : ∑ j, ext W j=0 := rawPacketExtend_sum_zero Q W hWs
  obtain ⟨x,_,hx⟩ := actualD1_sourceOnly_raw_minor_witness hk hs i true ev rate (ext W)
    hw₁ hw₂ (Matrix.of Y') hYonto Z rows cols hY'
  refine ⟨node,speed,hn,rows,cols,?_⟩
  exact sourceOnly_nonzero_in_common_physical_ring g (actualD1ThirdFrameIndex hk hs hU g)
    (actualD1RemovedEmbed k s g) (actualD1SourceLabelEmbed k s i)
    (actualD1SourceLabel_exterior k s i true) x Z _ hx
end
end RectangularH3.FirstAxes.SixOne
