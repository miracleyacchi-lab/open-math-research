import SixOneActualAAllExteriorRaw
import SixOneCommonSurj140
namespace RectangularH3.FirstAxes.SixOne
open Matrix MvPolynomial Function
noncomputable section

abbrev D1ReceiverPacket := Fin 3 × Bool

def actualD1ReceiverRawFamily {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U=6 ∨ U=7)
    (nodeA speedA : ∀ i : Fin 3, Fin (d1ActualPA k s i) → ℂ)
    (nodeB : ∀ i : Fin 3, Fin (d1ActualPB k s i) → ℂ)
    (p : D1ReceiverPacket) :
    let g := d1ActualPacketTarget p
    let u := actualD1EvenOwner p.1
    let L := Fin (d1ActualM k s u)
    let P := Fin (if p.2 then d1ActualPA k s p.1 else d1ActualPB k s p.1)
    Matrix (Fin (d1ActualK k s g) × Fin (d1ActualThirdWidth U g))
      ((L ⊕ P) ⊕ ActualD1ExteriorOther k s g u) (MvPolynomial (D1PhysicalVar k s U) ℂ) := by
  rcases p with ⟨i,b⟩
  cases b
  · let Q := actualD1PhysicalPacketPartitionB (s:=s) hk i
    let ev d := Q (Sum.inl d)
    let nb d j := actualD1SourceOmission hk hs i (ev d) (some j)
    let ext (f : Fin (d1ActualPB k s i) → ℂ) l := (Q.symm l).elim f (fun _ => 0)
    exact actualD1AllExteriorNumerator hk hs hU i false ev
      (actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
        ev nb (ext (nodeB i)) (ext (nodeB i)))
  · let Q := actualD1PhysicalPacketPartitionA (s:=s) hk i
    let ev d := Q (Sum.inl d)
    let nb d j := actualD1SourceOmission hk hs i (ev d) (some j)
    let ext (f : Fin (d1ActualPA k s i) → ℂ) l := (Q.symm l).elim f (fun _ => 0)
    exact actualD1AllExteriorNumerator hk hs hU i true ev
      (actualSourceRate (fun l => (Q.symm l).elim (fun _ => true) (fun _ => false))
        ev nb (ext (nodeA i)) (ext (speedA i)))

theorem actualD1_all_receivers_common_raw {k s U : ℕ}
    (hk : 9 ≤ k) (hs : s < 3) (hU : U=6 ∨ U=7)
    (D : MvPolynomial (D1PhysicalVar k s U) ℂ) (hD : D ≠ 0) :
    ∃ (nodeA speedA : ∀ i : Fin 3, Fin (d1ActualPA k s i) → ℂ)
      (nodeB : ∀ i : Fin 3, Fin (d1ActualPB k s i) → ℂ)
      (p : D1PhysicalVar k s U → ℂ),
      (∀ i, Injective (nodeA i)) ∧ (∀ i, Injective (nodeB i)) ∧ eval p D ≠ 0 ∧
      ∀ q : D1ReceiverPacket,
        Surjective ((actualD1ReceiverRawFamily hk hs hU nodeA speedA nodeB q).map (eval p)).mulVec := by
  classical
  have ha i := actualD1A_all_exterior_raw hk hs hU i
  have hb i := actualD1B_all_exterior_raw hk hs hU i
  choose nodeA speedA hnA pA hA using ha
  choose nodeB hnB pB hB using hb
  have he (q : D1ReceiverPacket) : ∃ p : D1PhysicalVar k s U → ℂ,
      Surjective ((actualD1ReceiverRawFamily hk hs hU nodeA speedA nodeB q).map (eval p)).mulVec := by
    rcases q with ⟨i,b⟩
    cases b
    · exact ⟨pB i,hB i⟩
    · exact ⟨pA i,hA i⟩
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  obtain ⟨p,hp,hq⟩ := normalized_common_receiver_open
    (actualD1ReceiverRawFamily hk hs hU nodeA speedA nodeB) he hD
  exact ⟨nodeA,speedA,nodeB,p,hnA,hnB,hp,hq⟩
end
end RectangularH3.FirstAxes.SixOne
#print axioms RectangularH3.FirstAxes.SixOne.actualD1_all_receivers_common_raw
