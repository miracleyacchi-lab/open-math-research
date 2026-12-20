import SixOneActualFullRawOfSource
import SixOneActualBSharedSourceMinor
namespace RectangularH3.FirstAxes.SixOne
open Matrix Module MvPolynomial Function
open scoped BigOperators
noncomputable section

theorem d1ActualInCount_packet_A (k s : ℕ) (i : Fin 3) :
    d1ActualInCount k s (d1ActualA i) = d1ActualPA k s i := by
  fin_cases i <;> rfl

theorem d1ActualInCount_packet_B (k s : ℕ) (i : Fin 3) :
    d1ActualInCount k s (d1ActualB i) = d1ActualPB k s i := by
  fin_cases i <;> rfl

theorem actualD1A_all_exterior_raw {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U = 6 ∨ U = 7) (i : Fin 3) :
    let P := Fin (d1ActualPA k s i)
    let Q := actualD1PhysicalPacketPartitionA (s:=s) hk i
    let ev : P → _ := fun d => Q (Sum.inl d)
    let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
    let ext := fun (f : P → ℂ) l => (Q.symm l).elim f (fun _ => 0)
    ∃ (node speed : P → ℂ), Injective node ∧ ∃ p : D1PhysicalVar k s U → ℂ,
      let rate := actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
        ev nb (ext node) (ext speed)
      Surjective ((actualD1AllExteriorNumerator hk hs hU i true ev rate).map (eval p)).mulVec := by
  classical
  let u := actualD1EvenOwner i
  let g := d1ActualA i
  let P := Fin (d1ActualPA k s i)
  let K := Fin (d1ActualK k s g)
  let T := Fin (d1ActualThirdWidth U g)
  let n := min (finrank ℂ (K × T → ℂ)) (d1ActualM k s u+d1ActualPA k s i)
  let Q := actualD1PhysicalPacketPartitionA (s:=s) hk i
  let ev (d : P) := Q (Sum.inl d)
  let nb d j := actualD1SourceOmission hk hs i (ev d) (some j)
  let ext (f : P→ℂ) l := (Q.symm l).elim f (fun _ => 0)
  obtain ⟨node,speed,hn,rows,cols,hD⟩ := actualD1A_source_nonzero_shared hk hs hU i
  let rate := actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
    ev nb (ext node) (ext speed)
  have hN : min (d1ActualK k s g*d1ActualThirdWidth U g)
      (d1ActualM k s u+d1ActualInCount k s g) ≤ n := by
    simp only [n,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,K,T,Fintype.card_fin,
      g,d1ActualInCount_packet_A,le_refl]
  obtain ⟨p,hp⟩ := actualD1_full_raw_of_source_minor hk hs hU i true ev rate n rows cols hN hD
  exact ⟨node,speed,hn,p,hp⟩

theorem actualD1B_all_exterior_raw {k s U : ℕ} (hk : 9 ≤ k) (hs : s < 3)
    (hU : U = 6 ∨ U = 7) (i : Fin 3) :
    let P := Fin (d1ActualPB k s i)
    let Q := actualD1PhysicalPacketPartitionB (s:=s) hk i
    let ev : P → _ := fun d => Q (Sum.inl d)
    let nb := fun d j => actualD1SourceOmission hk hs i (ev d) (some j)
    let ext := fun (f : P → ℂ) l => (Q.symm l).elim f (fun _ => 0)
    ∃ (node : P → ℂ), Injective node ∧ ∃ p : D1PhysicalVar k s U → ℂ,
      let rate := actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
        ev nb (ext node) (ext node)
      Surjective ((actualD1BllExteriorNumerator hk hs hU i false ev rate).map (eval p)).mulVec := by
  classical
  let u := actualD1EvenOwner i
  let g := d1ActualB i
  let P := Fin (d1ActualPB k s i)
  let K := Fin (d1ActualK k s g)
  let T := Fin (d1ActualThirdWidth U g)
  let n := min (finrank ℂ (K × T → ℂ)) (d1ActualM k s u+d1ActualPB k s i)
  let Q := actualD1PhysicalPacketPartitionB (s:=s) hk i
  let ev (d : P) := Q (Sum.inl d)
  let nb d j := actualD1SourceOmission hk hs i (ev d) (some j)
  let ext (f : P→ℂ) l := (Q.symm l).elim f (fun _ => 0)
  obtain ⟨node,hn,rows,cols,hD⟩ := actualD1B_source_nonzero_shared hk hs hU i
  let rate := actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
    ev nb (ext node) (ext node)
  have hN : min (d1ActualK k s g*d1ActualThirdWidth U g)
      (d1ActualM k s u+d1ActualInCount k s g) ≤ n := by
    simp only [n,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,K,T,Fintype.card_fin,
      g,d1ActualInCount_packet_B,le_refl]
  obtain ⟨p,hp⟩ := actualD1_full_raw_of_source_minor hk hs hU i false ev rate n rows cols hN hD
  exact ⟨node,hn,p,hp⟩
end
end RectangularH3.FirstAxes.SixOne
