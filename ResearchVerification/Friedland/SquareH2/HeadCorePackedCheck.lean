import ResearchVerification.Friedland.SquareH2.HeadCoreJointLift
import ResearchVerification.Friedland.SquareH2.CompactElimination1013

/-! Reuse retained fraction-free elimination, extracting only row orders. -/
namespace ResearchVerification.Friedland.SquareH2.HeadCorePackedCheck

open Matrix HeadCoreFiniteKernel
open scoped BigOperators

def rowValue (A : Array (Array ℤ)) (i j : ℕ) : ℤ :=
  (A[i]?.getD #[])[j]?.getD 0

def order (p r c n : ℕ) (A : Matrix (Fin r) (Fin c) ℤ) : Array ℕ := Id.run do
  let mut M := (Array.ofFn fun i : Fin r =>
    Array.ofFn fun j : Fin c => A i j % (p:ℤ))
  let mut codes := Array.range r
  for k in [:min n (min r c)] do
    let mut u := k
    for j in [k:r] do
      if rowValue M j k ≠ 0 then
        u := j
        break
    let a := M[k]?.getD #[]
    let b := M[u]?.getD #[]
    M := (M.set! k b).set! u a
    let x := codes[k]?.getD 0
    let y := codes[u]?.getD 0
    codes := (codes.set! k y).set! u x
    let pivot := rowValue M k k
    let upper := M[k]?.getD #[]
    for i in [k+1:r] do
      let mut row := M[i]?.getD #[]
      let z := row[k]?.getD 0
      if z ≠ 0 then
        for j in [k:c] do
          row := row.set! j ((pivot*(row[j]?.getD 0)-z*(upper[j]?.getD 0))%(p:ℤ))
        M := M.set! i row
  return codes

def index {n : ℕ} (a : Array ℕ) (i : Fin n) : Fin n :=
  ⟨(a[i.val]?.getD 0)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def permuted {r c : ℕ} (p n : ℕ) (A : Matrix (Fin r) (Fin c) ℤ) :
    Matrix (Fin r) (Fin c) ℤ :=
  let o := order p r c n A
  fun i j => A (index o i) j

def trace (b c l : ℕ) (h : b≤l) : List (Fin l × Fin (b+c)) :=
  List.ofFn (fun i : Fin b =>
    (⟨i.val,i.isLt.trans_le h⟩,finSumFinEquiv (.inl i)))

def borderRow (b l : ℕ) (h : b≤l) (i : Fin b) : Fin l :=
  ⟨i.val,i.isLt.trans_le h⟩

def residualRow (b l : ℕ) (_h : b≤l) (i : Fin (l-b)) : Fin l :=
  ⟨b+i.val,by have hi := i.isLt; omega⟩

def E {b c l : ℕ} (A : Matrix (Fin l) (Fin (b+c)) ℤ) (h : b≤l) :
    Tab l b c :=
  reduced (permuted 1009 b A) (trace b c l h)

def localOK {b c l : ℕ} (A : Matrix (Fin l) (Fin (b+c)) ℤ) (h : b≤l) : Bool :=
  let T := E A h
  CompactElimination1009.check
    (CompactElimination1009.ofMatrix (borderMinor T (borderRow b l h))) [] &&
  (List.finRange (l-b)).all (fun i =>
    (List.finRange b).all (fun j =>
      decide (RectangularReplay1009.entry T (residualRow b l h i)
        (finSumFinEquiv (.inl j)) % 1009=0)))

theorem local_sound {b c l : ℕ} (A : Matrix (Fin l) (Fin (b+c)) ℤ)
    (h : b≤l) (H : localOK A h=true) :
    IsUnit (modM (borderMinor (E A h) (borderRow b l h))) ∧
    ∀ i j,RectangularReplay1009.entry (E A h) (residualRow b l h i)
      (finSumFinEquiv (.inl j))%1009=0 := by
  obtain ⟨hb,hz⟩ := Bool.and_eq_true_iff.mp H
  refine ⟨check_unit _ [] hb,?_⟩
  intro i j
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hz i (List.mem_finRange i)) j (List.mem_finRange j))

def stackCode (s h t : ℕ) : (Fin s ⊕ (Fin h × Fin t)) ≃ Fin (s+h*t) :=
  ((Equiv.refl (Fin s)).sumCongr finProdFinEquiv).trans finSumFinEquiv

def fullStack {s h b c l : ℕ} (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ) (hb : b≤l) :
    Matrix (Fin (s+h*(l-b))) (Fin c) ℤ :=
  fun i j => match (stackCode s h (l-b)).symm i with
    | .inl u => C u j
    | .inr (u,v) => residual (E (A u) hb) (residualRow b l hb) v j

def stackAt {s h b c l : ℕ} (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ) (hb : b≤l)
    (hs : 0<s+h*(l-b)) : Fin c → Fin s ⊕ (Fin h × Fin (l-b)) :=
  let o := order 1009 (s+h*(l-b)) c c (fullStack C A hb)
  fun i => (stackCode s h (l-b)).symm ⟨
    (o[i.val]?.getD 0)%(s+h*(l-b)),Nat.mod_lt _ hs⟩

def identityTrace (n : ℕ) : List (Fin n × Fin n) :=
  List.ofFn (fun i => (i,i))

def stackOK {s h b c l : ℕ} (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ) (hb : b≤l)
    (hs : 0<s+h*(l-b)) : Bool :=
  CompactElimination1009.check (CompactElimination1009.ofMatrix
    (stackMinor C (fun i => E (A i) hb) (residualRow b l hb) (stackAt C A hb hs)))
    (identityTrace c)

theorem local_zero_checked {s h b c l : ℕ} (C : Matrix (Fin s) (Fin c) ℤ)
    (A : Fin h → Matrix (Fin l) (Fin (b+c)) ℤ) (hb : b≤l)
    (hs : 0<s+h*(l-b))
    (H : ∀ i,localOK (A i) hb=true) (Hstack : stackOK C A hb hs=true)
    (v : Fin c → ZMod 1009) (z : Fin h → Fin b → ZMod 1009)
    (hc : (modM C).mulVec v=0)
    (ha : ∀ i,(modM (A i)).mulVec (localVec v (z i))=0) :
    v=0 ∧ ∀ i,z i=0 := by
  have hp (i : Fin h) :
      (modM (permuted 1009 b (A i))).mulVec (localVec v (z i))=0 := by
    funext u
    exact congrFun (ha i) (index (order 1009 l (b+c) b (A i)) u)
  exact local_zero C (fun i => permuted 1009 b (A i)) (fun _ => trace b c l hb)
    (borderRow b l hb) (residualRow b l hb) (stackAt C A hb hs)
    (fun i => (local_sound (A i) hb (H i)).2)
    (fun i => (local_sound (A i) hb (H i)).1)
    (check_unit _ (identityTrace c) Hstack) v z hc hp

def crossOK {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  CompactElimination1009.check
    (CompactElimination1009.ofMatrix (permuted 1009 n A)) (identityTrace n) ||
  CompactElimination1013.check
    (CompactElimination1013.ofMatrix (permuted 1013 n A)) (identityTrace n)

theorem cross_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (H : crossOK A=true) (v : Fin n → ℂ)
    (hv : (A.map (Int.castRingHom ℂ)).mulVec v=0) : v=0 := by
  have hp (p : ℕ) : ((permuted p n A).map (Int.castRingHom ℂ)).mulVec v=0 := by
    funext i
    exact congrFun hv (index (order p n n n A) i)
  rcases Bool.or_eq_true_iff.mp H with h|h
  · apply Matrix.mulVec_injective_iff_isUnit.mpr
      (CompactElimination1009.complex_unit _ (identityTrace n) h)
    rw [hp,Matrix.mulVec_zero]
  · apply Matrix.mulVec_injective_iff_isUnit.mpr
      (CompactElimination1013.complex_unit _ (identityTrace n) h)
    rw [hp,Matrix.mulVec_zero]

#print axioms local_zero_checked
#print axioms cross_zero

end ResearchVerification.Friedland.SquareH2.HeadCorePackedCheck
