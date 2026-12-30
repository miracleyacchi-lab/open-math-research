import FBRadixPackedQuotient
import FBSpreadPackedDigitsV2

/- A row-level fixed inverse certificate. Only the original frozen inverse
   and exact integer quotient are supplied. The low-base digit bound is
   automatic; check exact spread and dot products once per row. -/
namespace RectangularH3.FBOriginalV24
open scoped BigOperators

theorem compact_fixed_inverse_rows {n p:Nat}
    (B A0 C0 Q0:Nat) (ARow CRow QRow PC PQ:Fin n→Nat)
    (pos:0<B) (a0:0<A0) (c0:0<C0) (q0:0<Q0)
    (cap:n*(A0-1)*(C0-1)<B) (qcap:p*(Q0-1)+1<B)
    (hc:∀ i,PC i=spreadDigits C0 B n (CRow i))
    (hq:∀ i,PQ i=spreadDigits Q0 B n (QRow i))
    (test:∀ i,packedRowDot A0 n (ARow i) PC=p*PQ i+B^i.val) :
    natZMatrix p (fun i j:Fin n=>radixDigit A0 (ARow i) j)*
      natZMatrix p (fun i j:Fin n=>radixDigit C0 (CRow i) j)=1 := by
  apply radix_inverse_packed_quotient B (A0-1) (C0-1) (Q0-1)
    (fun i j=>radixDigit A0 (ARow i) j) (fun i j=>radixDigit C0 (CRow i) j)
    (fun i j=>radixDigit Q0 (QRow i) j) PC PQ pos cap
  · intro i j
    have z:=Nat.mod_lt (ARow i / A0^j.val) a0
    change radixDigit A0 (ARow i) j≤A0-1
    unfold radixDigit
    omega
  · intro i j
    have z:=Nat.mod_lt (CRow i / C0^j.val) c0
    unfold radixDigit
    omega
  · intro i j
    have z:=Nat.mod_lt (QRow i / Q0^j.val) q0
    unfold radixDigit
    omega
  · exact qcap
  · intro i
    rw [hc,spreadDigits_eq_pack]
  · intro i
    rw [hq,spreadDigits_eq_pack]
  · intro i
    rw [←packedRowDot_eq_sum]
    exact test i

#print axioms compact_fixed_inverse_rows
end RectangularH3.FBOriginalV24
