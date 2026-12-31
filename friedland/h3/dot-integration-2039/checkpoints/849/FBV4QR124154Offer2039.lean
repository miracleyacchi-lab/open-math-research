import FBV4QR124154Layout2039
import QRLayoutOrbitOfferV4_2039
import FBV4SameMarkedStructural0V8_2039
import FBV4SingletonSameLocalV6_2039
import FBV4SingletonDistinctPairsV24_2039

namespace RectangularH3.FBOriginalV24
open RectangularH3.FAOriginalQR2039 RectangularH3.PaperPencil

theorem v4_row124_dispatch : ∀ i j:V4BlockIndex 1,
    v4pairDispatch 1 i j=0 ∨
    v4pairDispatch 1 i j=1 ∨
    v4pairDispatch 1 i j=5 ∨
    v4pairDispatch 1 i j=6 ∨
    v4pairDispatch 1 i j=7:=by
  decide +kernel

theorem v4_row124_local_pending (h1:V4LocalWitness 1) (h5:V4LocalWitness 5)
    (h6:V4LocalWitness 6):
    ∀ i j:V4BlockIndex 1,V4LocalWitness (v4pairDispatch 1 i j):=by
  intro i j
  rcases v4_row124_dispatch i j with e|e|e|e|e
  · rw [e]
    exact SM25Local.actual_same_pair
  · rw [e]
    exact h1
  · rw [e]
    exact h5
  · rw [e]
    exact h6
  · rw [e]
    exact v4_local_pair7_same

theorem v4_row154_dispatch : ∀ i j:V4BlockIndex 2,
    v4pairDispatch 2 i j=8 ∨
    v4pairDispatch 2 i j=9 ∨
    v4pairDispatch 2 i j=10 ∨
    v4pairDispatch 2 i j=11 ∨
    v4pairDispatch 2 i j=12 ∨
    v4pairDispatch 2 i j=13 ∨
    v4pairDispatch 2 i j=14 ∨
    v4pairDispatch 2 i j=15 ∨
    v4pairDispatch 2 i j=16 ∨
    v4pairDispatch 2 i j=17 ∨
    v4pairDispatch 2 i j=18:=by
  decide +kernel

theorem v4_row154_local_pending (h8:V4LocalWitness 8) (h9:V4LocalWitness 9)
    (h10:V4LocalWitness 10) (h11:V4LocalWitness 11):
    ∀ i j:V4BlockIndex 2,V4LocalWitness (v4pairDispatch 2 i j):=by
  intro i j
  rcases v4_row154_dispatch i j with e|e|e|e|e|e|e|e|e|e|e
  · rw [e]
    exact h8
  · rw [e]
    exact h9
  · rw [e]
    exact h10
  · rw [e]
    exact h11
  · rw [e]
    exact v4_local_pair12_distinct
  · rw [e]
    exact v4_local_pair13_same
  · rw [e]
    exact v4_local_pair14_distinct
  · rw [e]
    exact v4_local_pair15_distinct
  · rw [e]
    exact v4_local_pair16_distinct
  · rw [e]
    exact v4_local_pair17_distinct
  · rw [e]
    exact v4_local_pair18_same

theorem v4_qr_row124_original_offer_pending (h1:V4LocalWitness 1)
    (h5:V4LocalWitness 5) (h6:V4LocalWitness 6):
    ∃ mark:Fin 6↪Fin 451,
      QROriginalOrbitSeed2039 (a:=25) (b:=25) (c:=124)
        (R:=Fin 19) (B:=Fin 19) mark :=by
  have hk:2≤(6:Nat):=by decide
  have localWitness:∀i j:QRBlock 6 (1+0),
      QRLocalWitness2039 (qrLayoutPairSpec2039 v4QR124Layout hk v4QR124Free i j):=by
    intro i j
    rw [v4QR124_pair_spec_eq i j]
    exact v4ToQRLocalWitness _
      (v4_row124_local_pending h1 h5 h6 (v4QR124BlockId i) (v4QR124BlockId j))
  exact qrLayoutOrbitOffer2039 (c:=124) v4QR124Layout hk v4QR124Free (by decide) localWitness

theorem v4_qr_row154_original_offer_pending (h8:V4LocalWitness 8)
    (h9:V4LocalWitness 9) (h10:V4LocalWitness 10) (h11:V4LocalWitness 11):
    ∃ mark:Fin 6↪Fin 545,
      QROriginalOrbitSeed2039 (a:=27) (b:=27) (c:=154)
        (R:=Fin 21) (B:=Fin 21) mark :=by
  have hk:2≤(6:Nat):=by decide
  have localWitness:∀i j:QRBlock 6 (2+1),
      QRLocalWitness2039 (qrLayoutPairSpec2039 v4QR154Layout hk v4QR154Free i j):=by
    intro i j
    rw [v4QR154_pair_spec_eq i j]
    exact v4ToQRLocalWitness _
      (v4_row154_local_pending h8 h9 h10 h11 (v4QR154BlockId i) (v4QR154BlockId j))
  exact qrLayoutOrbitOffer2039 (c:=154) v4QR154Layout hk v4QR154Free (by decide) localWitness

#print axioms v4_row124_dispatch
#print axioms v4_row124_local_pending
#print axioms v4_row154_dispatch
#print axioms v4_row154_local_pending
#print axioms v4_qr_row124_original_offer_pending
#print axioms v4_qr_row154_original_offer_pending
end RectangularH3.FBOriginalV24
