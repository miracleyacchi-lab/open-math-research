import FBPackedPhysicalProduct
import FBSpreadPackedDigitsV2

open Matrix
open scoped BigOperators
namespace FACombo.R5
open RectangularH3.FBOriginalV24

/-- Exact packed modular rectangular product via packed quotient and
remainder rows. Each row is one integer equality; all no-carry digit
bounds are generic. This generalizes the already accepted special
packed inverse row test to arbitrary literal stage/correction products.
It reduces to packedNat injectivity, not native computation or trust in
a supplied modular result. -/
theorem compact_rect_product2039 {m n k p : ℕ} (B Q0 : ℕ)
    (ARow : Fin m→ℕ) (CRow : Fin k→ℕ) (RRow QRow : Fin m→ℕ)
    (PC : Fin k→ℕ) (PR PQ : Fin m→ℕ)
    (hp:0<p) (hB:0<B) (hQ:0<Q0)
    (cap:k*(p-1)*(p-1)<B) (qcap:p*(Q0-1)+(p-1)<B)
    (hc:∀i,PC i=spreadDigits p B n (CRow i))
    (hr:∀i,PR i=spreadDigits p B n (RRow i))
    (hq:∀i,PQ i=spreadDigits Q0 B n (QRow i))
    (test:∀i,packedRowDot p k (ARow i) PC=p*PQ i+PR i) :
    natRectMatrix p (fun (i:Fin m) (j:Fin k)=>radixDigit p (ARow i) j) *
      natRectMatrix p (fun (i:Fin k) (j:Fin n)=>radixDigit p (CRow i) j)=
        natRectMatrix p (fun (i:Fin m) (j:Fin n)=>radixDigit p (RRow i) j) := by
  apply natMatrix_mod_product
  intro i j
  let a : Fin k→ℕ:=radixDigit p (ARow i)
  let C : Fin k→Fin n→ℕ:=fun t=>radixDigit p (CRow t)
  let R : Fin n→ℕ:=radixDigit p (RRow i)
  let Q : Fin n→ℕ:=radixDigit Q0 (QRow i)
  have al (t:Fin k) : a t≤p-1 := by
    have lt:=Nat.mod_lt (ARow i / p^t.val) hp
    change a t<p at lt
    omega
  have cl (t:Fin k) (u:Fin n) : C t u≤p-1 := by
    have lt:=Nat.mod_lt (CRow t / p^u.val) hp
    change C t u<p at lt
    omega
  have rl (u:Fin n) : R u<p := Nat.mod_lt _ hp
  have ql (u:Fin n) : Q u≤Q0-1 := by
    have lt:=Nat.mod_lt (QRow i / Q0^u.val) hQ
    change Q u<Q0 at lt
    omega
  have leftBound (u:Fin n) : (∑t:Fin k,a t*C t u)<B := by
    calc
      _ ≤ ∑_t:Fin k,(p-1)*(p-1) := Finset.sum_le_sum (fun t _=>Nat.mul_le_mul (al t) (cl t u))
      _ = k*(p-1)*(p-1) := by simp [Nat.mul_assoc]
      _ < B := cap
  have rightBound (u:Fin n) : p*Q u+R u<B := by
    have hl:=Nat.mul_le_mul_left p (ql u)
    have hrl : R u≤p-1 := by have h:=rl u;omega
    omega
  have packP : packNat B (fun u=>∑t:Fin k,a t*C t u)=p*PQ i+PR i := by
    rw [packNat_dot]
    have he : (∑t:Fin k,a t*packNat B (C t))=∑t:Fin k,a t*PC t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hc,spreadDigits_eq_pack]
      rfl
    rw [he,←packedRowDot_eq_sum]
    exact test i
  have packR : packNat B (fun u=>p*Q u+R u)=p*PQ i+PR i := by
    rw [hq,hr,spreadDigits_eq_pack,spreadDigits_eq_pack]
    unfold packNat
    simp only [Nat.add_mul,Finset.sum_add_distrib,Finset.mul_sum,Nat.mul_assoc]
    rfl
  have he := congrFun (packNat_inj hB
    (fun u:Fin n=>∑t:Fin k,a t*C t u)
    (fun u:Fin n=>p*Q u+R u)
    leftBound rightBound (packP.trans packR.symm)) j
  change (∑t:Fin k,a t*C t j)%p=R j
  rw [he,Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (rl j)]

#print axioms compact_rect_product2039
end FACombo.R5
