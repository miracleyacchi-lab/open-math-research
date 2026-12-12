import ResearchVerification.Friedland.SquareH2.EvenReducedCertificate
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-! An exact coverage certificate without one proof term for every
coordinate and its reverse-table lookup. The active coordinate list
is a filtered bijective enumeration of the actual row space. -/
namespace ResearchVerification.Friedland.SquareH2.ReducedCoverEnumeration

open EvenLiteralCertificate EvenReducedCertificate

/-- Match the retained coordinate order: cells (j,l), then slice a.
This changes only enumeration order, not the rowCode encoding. -/
def cellOrder (m : ℕ) : Fin ((m*m)*2) ≃ Row m :=
  (finProdFinEquiv : Fin (m*m) × Fin 2 ≃ Fin ((m*m)*2)).symm |>.trans
    ((Equiv.prodComm (Fin (m*m)) (Fin 2)).trans
      ((Equiv.refl (Fin 2)).prodCongr
        (finProdFinEquiv : Fin m × Fin m ≃ Fin (m*m)).symm))

def activeRows (m k : ℕ) (t : Fin m → ℤ) : List (Row m) :=
  (List.ofFn (fun i : Fin ((m*m)*2) => cellOrder m i)).filter
    (fun q => decide (active k t q))

theorem activeRows_nodup (m k : ℕ) (t : Fin m → ℤ) :
    (activeRows m k t).Nodup := by
  unfold activeRows
  exact (List.nodup_ofFn_ofInjective (cellOrder m).injective).filter _

theorem mem_activeRows (m k : ℕ) (t : Fin m → ℤ) (q : Row m) :
    q ∈ activeRows m k t ↔ active k t q := by
  unfold activeRows
  rw [List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro h
    refine ⟨?_, decide_eq_true h⟩
    apply (List.mem_ofFn' _ q).mpr
    exact ⟨(cellOrder m).symm q, (cellOrder m).apply_symm_apply q⟩

/-- Equality of the exact retained list with the canonical active list
proves all three clauses of covers, including surjectivity. -/
theorem covers_of_enumeration {r m : ℕ}
    (L : Layout) (D : ReducedData) (b : ℕ)
    (hr : 0 < r) (hm : 0 < m)
    (h : List.ofFn (coordAt D hm) =
      activeRows m D.own.size (slope L D b hr)) :
    covers L D b hr hm := by
  have hnd : (List.ofFn (coordAt D hm)).Nodup := by
    rw [h]
    exact activeRows_nodup _ _ _
  have hi : Function.Injective (coordAt D hm) :=
    List.nodup_ofFn.mp hnd
  have hmem (q : Row m) : q ∈ List.ofFn (coordAt D hm) ↔
      active D.own.size (slope L D b hr) q := by
    rw [h,mem_activeRows]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply (hmem _).mp
    exact (List.mem_ofFn' _ _).mpr ⟨i,rfl⟩
  · intro i j hij
    exact hi hij
  · intro q hq
    exact (List.mem_ofFn' _ _).mp ((hmem q).mpr hq)

#print axioms activeRows_nodup
#print axioms mem_activeRows
#print axioms covers_of_enumeration
end ResearchVerification.Friedland.SquareH2.ReducedCoverEnumeration
