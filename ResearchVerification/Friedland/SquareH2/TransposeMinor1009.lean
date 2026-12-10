import ResearchVerification.Friedland.SquareH2.CompactElimination1009

/-! The selector is an untrusted executable producer, not a rank
axiom. It returns original equation codes, after fraction-free
elimination over GF(1009). The selected literal minor is subsequently
checked by the existing sound compact checker. No dense pivot arrays
are stored in the repository. -/

namespace ResearchVerification.Friedland.SquareH2.TransposeMinor1009

open Matrix
open scoped BigOperators

def rowValue (A : Array (Array ℤ)) (i j : ℕ) : ℤ :=
  ((A[i]?.getD #[])[j]?.getD 0)

def select (A : Array (Array ℤ)) (codes : Array ℕ) (n : ℕ) : Array ℕ := Id.run do
  let mut M := A.map (fun row => row.map (· % 1009))
  let mut order := codes
  for k in [:n] do
    let mut p := k
    for j in [k:M.size] do
      if rowValue M j k ≠ 0 then
        p := j
        break
    let a := M[k]?.getD #[]
    let b := M[p]?.getD #[]
    M := (M.set! k b).set! p a
    let u := order[k]?.getD 0
    let v := order[p]?.getD 0
    order := (order.set! k v).set! p u
    let pivot := rowValue M k k
    let upper := M[k]?.getD #[]
    for i in [k+1:M.size] do
      let mut row := M[i]?.getD #[]
      let z := row[k]?.getD 0
      if z ≠ 0 then
        for j in [k:n] do
          row := row.set! j ((pivot*(row[j]?.getD 0)-z*(upper[j]?.getD 0))%1009)
        M := M.set! i row
  return (Array.range n).map (fun j => order[j]?.getD 0)

/-- The pre-permuted selected equation matrix is checked by ordinary
elimination with identity row swaps. It is the transpose of the
selected tensor-column matrix. -/
def check {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  CompactElimination1009.check (CompactElimination1009.ofMatrix A.transpose)
    (List.ofFn (fun i : Fin n => (i,i)))

theorem complex_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : check A=true) : IsUnit (A.map (Int.castRingHom ℂ)) := by
  have H := CompactElimination1009.complex_unit A.transpose
    (List.ofFn (fun i : Fin n => (i,i))) h
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp H
  have he : A.transpose.map (Int.castRingHom ℂ)=
      (A.map (Int.castRingHom ℂ)).transpose := rfl
  rw [he,Matrix.det_transpose] at hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hd

/-- Transfer a checked minor to its original actual matrix with an
arbitrary selected-column map and an exact row equivalence. -/
theorem surjective {Q D : Type} [Fintype D] [DecidableEq D]
    {n : ℕ} (M : Matrix Q D ℂ) (A : Matrix (Fin n) (Fin n) ℤ)
    (e : Fin n ≃ Q) (c : Fin n → D)
    (he : ∀ i j,M (e i) (c j)=(A i j:ℂ))
    (h : check A=true) : Function.Surjective M.mulVec := by
  classical
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr (complex_unit A h)
  intro T
  obtain ⟨v,hv⟩ := hs (fun i => T (e i))
  refine ⟨fun d => ∑ j : Fin n,if c j=d then v j else 0,?_⟩
  funext q
  obtain ⟨i,rfl⟩ := e.surjective q
  rw [TensorBorderGlue.mulVec_column_extension]
  simp_rw [he]
  exact congrFun hv i

#print axioms complex_unit
#print axioms surjective

end ResearchVerification.Friedland.SquareH2.TransposeMinor1009
