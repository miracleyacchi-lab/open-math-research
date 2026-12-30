import QRFixedKey03MediumPackedRawV1_2039
namespace RectangularH3.FAOriginalQR2039.FixedKey03
open Matrix RectangularH3.FBOriginalV24
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
theorem FWpcBound:∀i:Fin 39,FWpc i<1099511627776^42:=by decide +kernel
theorem FWpdBound:∀i:Fin 14,FWpd i<1099511627776^42:=by decide +kernel
theorem FWrightRaw:∀i:Fin 39,spreadDigits 1024 1099511627776 42 (WmedData[i.val]!)=FWpc i:=by decide +kernel
theorem FWright (i:Fin 39) (j:Fin 42):radixDigit 1099511627776 (FWpc i) j=Wmed i j :=
  spread_read2039 (by decide) (by decide) (FWpcBound i) (FWrightRaw i) j
theorem FWtestRaw:∀i:Fin 14,packedRowDot 1024 39 (FmedData[i.val]!) FWpc=FWpd i:=by decide +kernel
theorem FWtest (i:Fin 14):(∑j:Fin 39,Fmed i j*FWpc j)=FWpd i:=
  (packedRowDot_eq_sum 1024 39 (FmedData[i.val]!) FWpc).symm.trans (FWtestRaw i)
theorem FWoutRaw:∀i:Fin 14,residueSpread2039 1099511627776 1024 1009 42 (FWpd i)=FWmedData[i.val]!:=by decide +kernel
theorem FWoutBound:∀i:Fin 14,FWmedData[i.val]!<1024^42:=by decide +kernel
theorem FWout (i:Fin 14)(j:Fin 42):radixDigit 1099511627776 (FWpd i) j%1009=FWmed i j:=
  residue_read2039 (by decide) (by decide) (FWoutBound i) (FWoutRaw i) j
theorem FWprod (i:Fin 14)(j:Fin 42):(∑ u:Fin 39,Fmed i u*Wmed u j)%1009=FWmed i j:=
  packed_physical_product (p:=1009) 1099511627776 1023 1023 Fmed Wmed FWmed FWpc FWpd
    (by decide) (by decide)
    (fun _ _=>Nat.le_of_lt_succ (Nat.mod_lt _ (by decide:0<1024)))
    (fun _ _=>Nat.le_of_lt_succ (Nat.mod_lt _ (by decide:0<1024)))
    FWright FWpcBound FWpdBound FWtest FWout i j
#print axioms FWprod
end
end RectangularH3.FAOriginalQR2039.FixedKey03
