import QRFastPackedReadsV1_2039
import QRPhysicalPackedIntReadV1_2039
import FBPackedKroneckerRows
import FBPackedInverseRowsV2
open Matrix
open scoped BigOperators
namespace RectangularH3.FA2039S
open RectangularH3.FBOriginalV24

def s4LowMat {m n:Nat} (rows:Fin m→Nat) : Matrix (Fin m) (Fin n) (ZMod 1009) :=
 natRectMatrix 1009 (fun i j=>radixDigit 1024 (rows i) j)

theorem s4LowDigitBound {n:Nat} (z:Nat) (j:Fin n) : radixDigit 1024 z j≤1023 := by
 unfold radixDigit
 have e:=Nat.mod_lt (z/1024^j.val) (by decide:0<1024)
 omega

theorem s4PackedNatRead {n B z:Nat} (f:Fin n→Nat) (pos:0<B)
 (hf:∀j,f j<B) (hz:z<B^n) (eq:qrPackFun B n f=z) (j:Fin n) :
 radixDigit B z j=f j := by
 have hp:packNat B f=packNat B (radixDigit B z:Fin n→Nat) := by
   rw [←qrPackFun_eq,packNat_digits pos _ hz]
   exact eq
 exact congrFun (packNat_inj pos f (radixDigit B z) hf (fun _=>Nat.mod_lt _ pos) hp).symm j

theorem s4PackedRectMod {m k n:Nat} (B:Nat)
 (ARow:Fin m→Nat) (CRow:Fin k→Nat) (RRow:Fin m→Nat)
 (PC:Fin k→Nat) (PD:Fin m→Nat)
 (Blem:1024≤B) (cap:k*1023*1023<B)
 (hC:∀i,spreadDigits 1024 B n (CRow i)=PC i)
 (cBound:∀i,PC i<B^n) (dBound:∀i,PD i<B^n)
 (test:∀i,packedRowDot 1024 k (ARow i) PC=PD i)
 (outBound:∀i,RRow i<1024^n)
 (outEq:∀i,residueSpread2039 B 1024 1009 n (PD i)=RRow i) :
 s4LowMat (n:=k) ARow * s4LowMat (n:=n) CRow = s4LowMat (n:=n) RRow := by
  let A:Fin m→Fin k→Nat:=fun i j=>radixDigit 1024 (ARow i) j
  let C:Fin k→Fin n→Nat:=fun i j=>radixDigit 1024 (CRow i) j
  let R:Fin m→Fin n→Nat:=fun i j=>radixDigit 1024 (RRow i) j
  have pos:0<B:=by omega
  have eq:∀i j,(∑ t:Fin k,A i t*C t j)%1009=R i j :=
    packed_physical_product (p:=1009) B 1023 1023 A C R PC PD
      pos cap
      (fun i j=>s4LowDigitBound (ARow i) j)
      (fun i j=>s4LowDigitBound (CRow i) j)
      (fun i j=>spread_read2039 (by decide) Blem (cBound i) (hC i) j)
      cBound dBound
      (fun i=>by rw [←packedRowDot_eq_sum];exact test i)
      (fun i j=>residue_read2039 (by decide) (by decide) (outBound i) (outEq i) j)
  exact natMatrix_mod_product A C R eq
#print axioms s4PackedNatRead
#print axioms s4PackedRectMod
end RectangularH3.FA2039S

namespace RectangularH3.FA2039S
open Matrix
open RectangularH3.FBOriginalV24
open scoped BigOperators
theorem s4PackedSingleRowMod {k n:Nat} (B:Nat) (ARow RRow PD:Nat)
 (CRow PC:Fin k→Nat)
 (Blem:1024≤B) (cap:k*1023*1023<B)
 (hC:∀i,spreadDigits 1024 B n (CRow i)=PC i)
 (cBound:∀i,PC i<B^n) (dBound:PD<B^n)
 (test:packedRowDot 1024 k ARow PC=PD)
 (outBound:RRow<1024^n)
 (outEq:residueSpread2039 B 1024 1009 n PD=RRow) :
 ∀ j:Fin n,
  (∑t:Fin k,(radixDigit 1024 ARow t:ZMod 1009)*(radixDigit 1024 (CRow t) j:ZMod 1009)) =
    (radixDigit 1024 RRow j:ZMod 1009) := by
  have h:=s4PackedRectMod (m:=1) (n:=n) B (fun _=>ARow) CRow (fun _=>RRow)
    PC (fun _=>PD) Blem cap hC cBound (fun _=>dBound) (fun _=>test)
    (fun _=>outBound) (fun _=>outEq)
  intro j
  have e:=congrArg (fun M:Matrix (Fin 1) (Fin n) (ZMod 1009)=>M 0 j) h
  simpa [s4LowMat,natRectMatrix,Matrix.mul_apply] using e
#print axioms s4PackedSingleRowMod
end RectangularH3.FA2039S
