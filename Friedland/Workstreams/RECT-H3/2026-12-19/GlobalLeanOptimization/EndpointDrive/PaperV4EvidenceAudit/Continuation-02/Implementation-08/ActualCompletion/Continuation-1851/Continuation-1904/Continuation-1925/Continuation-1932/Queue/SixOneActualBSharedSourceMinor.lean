import SixOneActualASharedSourceMinor
import SixOneActualBSourceRank
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module MvPolynomial Function
open scoped BigOperators
noncomputable section

theorem actualD1B_source_nonzero_shared {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3) :
    let g := d1ActualB i
    let u := actualD1EvenOwner i
    let L := Fin (d1ActualM k s u)
    let P := Fin (d1ActualPB k s i)
    let K := Fin (d1ActualK k s g)
    let T := Fin (d1ActualThirdWidth U g)
    let n := min (finrank ℂ (K × T → ℂ)) (d1ActualM k s u+d1ActualPB k s i)
    let Q := actualD1PhysicalPacketPartitionB (s:=s) hk i
    let ev : P → L := fun d => Q (Sum.inl d)
    let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
    let ext := fun (f : P → ℂ) l => (Q.symm l).elim f (fun _ => 0)
    ∃ (node : P → ℂ), Injective node ∧
      ∃ (rows : Fin n ↪ K × T) (cols : Fin n ↪ L ⊕ P),
        let rate := actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
          ev nb (ext node) (ext node)
        sourceSharedSubst g (actualD1ThirdFrameIndex hk hs hU g)
          (actualD1RemovedEmbed k s g) (actualD1SourceLabelEmbed k s i)
          ((Matrix.submatrix (actualD1SourceOnlyRawMatrix hk hs i g ev rate) rows cols).det) ≠ 0 := by
  classical
  dsimp only
  let u := actualD1EvenOwner i
  let g := d1ActualB i
  let P := Fin (d1ActualPB k s i)
  let L := Fin (d1ActualM k s u)
  let K := Fin (d1ActualK k s g)
  let T := Fin (d1ActualThirdWidth U g)
  let n := min (finrank ℂ (K × T → ℂ)) (d1ActualM k s u+d1ActualPB k s i)
  let Q := actualD1PhysicalPacketPartitionB (s:=s) hk i
  let ev (d : P) := Q (Sum.inl d)
  let nb d j := actualD1SourceOmission hk hs i (ev d) (some j)
  let ext (f : P → ℂ) l := (Q.symm l).elim f (fun _ => 0)
  have hb := (d1ActualEvenBudget hk hs hU i).2.2
  have hWsupp : ∃ W : P → ℂ, (∑ j,W j=0) ∧ ∀ j, W j ≠ 0 := by
    by_cases hp : Nonempty P
    · obtain ⟨j₀⟩ := hp
      have hp' : 2 ≤ d1ActualPB k s i := by
        have := j₀.isLt
        omega
      let ea := finCongr (show d1ActualPB k s i - 1 + 1 = d1ActualPB k s i by omega)
      refine ⟨actualPacketWeight ea.toEmbedding,actualPacketWeight_sum_zero _,?_⟩
      intro j
      obtain ⟨j',rfl⟩ := ea.surjective j
      exact actualPacketWeight_nonzero_on _ (by omega) j'
    · exact ⟨0,by simp,fun j => False.elim (hp ⟨j⟩)⟩
  obtain ⟨W,hWs,hW⟩ := hWsupp
  let node (j : P) : ℂ := (j.val : ℂ)
  have hn : Injective node := by
    intro x y h
    apply Fin.ext
    change (x.val : ℂ) = (y.val : ℂ) at h
    exact_mod_cast h
  obtain ⟨Y,Z,h⟩ := actualD1B_source_rank_all_packets hk hs hU i node W hn hWs hW
  let rate := actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
    ev nb (ext node) (ext node)
  let w d j := ext W (nb d j)
  have hrank : n ≤ (sourceOnlyPhysicalMatrix Y Z ev nb rate w).rank := h
  obtain ⟨rows,cols,hdet⟩ := sourceOnly_choose_literal_minor _ n hrank
  have hcap : Fintype.card K ≤ Fintype.card L := by
    simpa only [K,L,Fintype.card_fin] using d1ActualExterior_capacity (s:=s) hk u g
  obtain ⟨Y',hY',hYonto⟩ := sourceOnly_keep_minor_and_onto Z ev nb rate w rows cols hcap Y hdet
  have hWV : ∃ V : L → ℂ, V ≠ 0 ∧ (∑ j,V j=0) ∧
      (fun d j => V (nb d j)) = w := by
    by_cases hP : Nonempty P
    · obtain ⟨j⟩ := hP
      exact ⟨ext W,rawPacketExtend_ne_zero Q W j (hW j),rawPacketExtend_sum_zero Q W hWs,rfl⟩
    · have hL : 2 ≤ d1ActualM k s u := by
        have hA : 2 ≤ d1ActualPA k s i := (d1OddRoster_actual hk hs hU i).2.1
        have hh := d1ActualSplit_counts k s hk i
        rw [show u = actualD1EvenOwner i from rfl, actualD1EvenOwner_M]
        omega
      let a : Fin (1+1) ↪ L := Fin.castLEEmb hL
      let V := actualPacketWeight a
      have hnz : V ≠ 0 := fun hz =>
        actualPacketWeight_nonzero_on a (by decide) 0 (congrFun hz (a 0))
      exact ⟨V,hnz,actualPacketWeight_sum_zero a,funext fun d => False.elim (hP ⟨d⟩)⟩
  obtain ⟨V,hV,hVs,hVeq⟩ := hWV
  obtain ⟨x,_,hx⟩ := actualD1_sourceOnly_raw_minor_witness hk hs i false ev rate V
    hV hVs (Matrix.of Y') hYonto Z rows cols (by rw [hVeq]; exact hY')
  refine ⟨node,hn,rows,cols,?_⟩
  exact sourceOnly_nonzero_in_common_physical_ring g (actualD1ThirdFrameIndex hk hs hU g)
    (actualD1RemovedEmbed k s g) (actualD1SourceLabelEmbed k s i)
    (actualD1SourceLabel_exterior k s i false) x Z _ hx
end
end RectangularH3.FirstAxes.SixOne
