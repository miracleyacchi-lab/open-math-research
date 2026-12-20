import SixOneActualASourceRank
import SixOneActualBCommonLinear
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module
open scoped BigOperators
noncomputable section

theorem d1_singleton_rows_to_fibers {P T I : Type*} [Fintype P] [DecidableEq P] [DecidableEq T]
    (group : P → T) (hg : Function.Injective group)
    (a : Unit ⊕ Unit → I) (node W speed : P → ℂ) (Y : P → I → ℂ)
    (hh : ∀ j, (d1ClusterMinor (fun _ : Unit => j)
      (fun _ h => W h / (node h - node j)) speed (fun h c => Y h (a c))).det ≠ 0) :
    ∃ axis : (t : T) → ({p // group p=t} ⊕ {p // group p=t}) → I,
      ∀ t, (d1ClusterMinor (fun j : {p // group p=t} => j.val)
        (fun i h => W h / (node h-node i.val)) speed (fun h c => Y h (axis t c))).det ≠ 0 := by
  let axis (t : T) (c : {p // group p=t} ⊕ {p // group p=t}) :=
    a (c.elim (fun _ => Sum.inl ()) (fun _ => Sum.inr ()))
  refine ⟨axis,fun t => ?_⟩
  by_cases ht : ∃ p, group p=t
  · obtain ⟨p,hp⟩ := ht
    let e : {q // group q=t} ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨p,hp⟩
        left_inv := fun q => Subtype.ext (hg (hp.trans q.property.symm))
        right_inv := fun _ => rfl }
    let E := Equiv.sumCongr e e
    rw [← Matrix.det_submatrix_equiv_self E.symm]
    have H :
      (d1ClusterMinor (fun j : {q // group q=t} => j.val)
        (fun i h => W h / (node h-node i.val)) speed (fun h c => Y h (axis t c))).submatrix E.symm E.symm =
        d1ClusterMinor (fun _ : Unit => p) (fun _ h => W h / (node h-node p)) speed
          (fun h c => Y h (a c)) := by
      ext j c
      rcases j with ⟨⟩|⟨⟩ <;> rcases c with ⟨⟩|⟨⟩ <;> rfl
    rw [H]
    exact hh p
  · let : IsEmpty {p // group p=t} := ⟨fun p => ht ⟨p.val,p.property⟩⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero

theorem actualD1B_source_rank {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3)
    (node W : Fin (d1ActualPB k s i) → ℂ) (hn : Function.Injective node) (hsum : ∑ j,W j = 0)
    (j₀ : Fin (d1ActualPB k s i)) (hW : W j₀ ≠ 0) :
    let L := Fin (d1ActualM k s (actualD1EvenOwner i))
    let P := Fin (d1ActualPB k s i)
    let K := Fin (d1ActualK k s (d1ActualB i))
    let T := Fin (d1ActualThirdWidth U (d1ActualB i))
    let partition := actualD1PhysicalPacketPartitionB (s:=s) hk i
    let ev : P → L := fun d => partition (Sum.inl d)
    let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
    let ext := fun (f : P → ℂ) l => (partition.symm l).elim f (fun _ => 0)
    ∃ (Y : K → L → ℂ) (Z : L → T → ℂ),
      min (finrank ℂ (K × T → ℂ)) (d1ActualM k s (actualD1EvenOwner i) + d1ActualPB k s i) ≤
        finrank ℂ (LinearMap.range (sourceOnlyPhysicalMatrix Y Z ev nb
          (actualSourceRate (fun l => (partition.symm l).elim (fun _ => true) (fun _ => false))
            ev nb (ext node) (ext node)) (fun d j => ext W (nb d j))).mulVecLin) := by
  classical
  dsimp only
  obtain ⟨axis,third,Y,hd⟩ := actualD1B_common_linear_witness hk hs hU i node W hn hsum j₀ hW
  let Q := actualD1PhysicalPacketPartitionB (s:=s) hk i
  obtain ⟨axis',ha⟩ := d1_singleton_rows_to_fibers third third.injective axis node W node Y hd
  obtain ⟨Y',Z',h⟩ := sourceOnly_complete_literal_packet Q
    (fun d => actualD1SourceOmission hk hs i (Q (Sum.inl d)))
    (fun _ => actualD1SourceOmission_none hk hs i _) node node W third axis' Y ha
  refine ⟨Y',Z',?_⟩
  have hcard : 2*d1ActualPB k s i + d1ActualPA k s i =
      d1ActualM k s (actualD1EvenOwner i) + d1ActualPB k s i := by
    have hs' := d1ActualSplit_counts k s hk i
    rw [actualD1EvenOwner_M]
    omega
  simp only [Fintype.card_fin,hcard] at h
  exact h

theorem actualD1B_source_rank_all_packets {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U=6 ∨ U=7) (i : Fin 3)
    (node W : Fin (d1ActualPB k s i) → ℂ) (hn : Function.Injective node) (hsum : ∑ j,W j = 0)
    (hW : ∀ j, W j ≠ 0) :
    let L := Fin (d1ActualM k s (actualD1EvenOwner i))
    let P := Fin (d1ActualPB k s i)
    let K := Fin (d1ActualK k s (d1ActualB i))
    let T := Fin (d1ActualThirdWidth U (d1ActualB i))
    let partition := actualD1PhysicalPacketPartitionB (s:=s) hk i
    let ev : P → L := fun d => partition (Sum.inl d)
    let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
    let ext := fun (f : P → ℂ) l => (partition.symm l).elim f (fun _ => 0)
    ∃ (Y : K → L → ℂ) (Z : L → T → ℂ),
      min (finrank ℂ (K × T → ℂ)) (d1ActualM k s (actualD1EvenOwner i) + d1ActualPB k s i) ≤
        finrank ℂ (LinearMap.range (sourceOnlyPhysicalMatrix Y Z ev nb
          (actualSourceRate (fun l => (partition.symm l).elim (fun _ => true) (fun _ => false))
            ev nb (ext node) (ext node)) (fun d j => ext W (nb d j))).mulVecLin) := by
  classical
  by_cases hp : Nonempty (Fin (d1ActualPB k s i))
  · obtain ⟨j₀⟩ := hp
    exact actualD1B_source_rank hk hs hU i node W hn hsum j₀ (hW j₀)
  · dsimp only
    let P := Fin (d1ActualPB k s i)
    let T := Fin (d1ActualThirdWidth U (d1ActualB i))
    let K := Fin (d1ActualK k s (d1ActualB i))
    let group : P → T := fun j => False.elim (hp ⟨j⟩)
    let axis (t : T) (v : {j // group j=t} ⊕ {j // group j=t}) : K :=
      False.elim (hp ⟨v.elim Subtype.val Subtype.val⟩)
    let Y : P → K → ℂ := fun j => False.elim (hp ⟨j⟩)
    let Q := actualD1PhysicalPacketPartitionB (s:=s) hk i
    have ha (t : T) : (d1ClusterMinor (fun j : {p // group p=t} => j.val)
        (fun i h => W h / (node h-node i.val)) node (fun h c => Y h (axis t c))).det ≠ 0 := by
      let : IsEmpty {p // group p=t} := ⟨fun p => hp ⟨p.val⟩⟩
      rw [Matrix.det_isEmpty]
      exact one_ne_zero
    obtain ⟨Y',Z',h⟩ := sourceOnly_complete_literal_packet Q
      (fun d => actualD1SourceOmission hk hs i (Q (Sum.inl d)))
      (fun _ => actualD1SourceOmission_none hk hs i _) node node W group axis Y ha
    refine ⟨Y',Z',?_⟩
    have hcard : 2*d1ActualPB k s i + d1ActualPA k s i =
        d1ActualM k s (actualD1EvenOwner i) + d1ActualPB k s i := by
      have hs' := d1ActualSplit_counts k s hk i
      rw [actualD1EvenOwner_M]
      omega
    simp only [Fintype.card_fin,hcard] at h
    exact h
end
end RectangularH3.FirstAxes.SixOne
