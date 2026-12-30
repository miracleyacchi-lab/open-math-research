import FBPackedPhysicalProduct
import FBPivotKernel
import FBSelectedColumns
import Mathlib.Data.Complex.Basic
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.FBCertPair04
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
abbrev K := ZMod 1009
def XData : Array Nat := #[
  0x120e92ea32589af50efa0547fee4eb8a3f2858de6e5a973c2e782d900200750,
  0x344f4106e785b4c3224d80558267399ee69995139f45653af046b48d3411507,
  0x3bb709835c82e4a0fb78a1a28fe8613aef15fcc07d62f424a5461f250676350,
  0x723767eb51ba0ec65d07338b5af9fcae6838f4c21fd4da6452112debcb23d4,
  0x2cc9e45c4a80b671fcf7b1d8b884370736b8b644538492f4adef62832ad84d2,
  0x2f5be5046e90ed09f888f49749041ebf02acab2ba6ee1d472f467acfc20f5c0,
  0x16d36dfbcf5626117e793dbea48a8d240eeb7163d0e65f6cf3a203fb99c7609,
  0x1d0f4eeed6d9ff57e7d89fc9c1cc8676035c03064a50cf0e96b49e0a1bbec6e,
  0x2ec189cba692650103010eb478c6535b205f68cd2bf2ca0542087ee73bc3b4b,
  0x3e5dcaca2cd4db11fcd5a1f34f9f60eb0e7ad04dec9c5358b713b94181207ec,
  0x378d348fc5e5ff2c50f2ae59f4dba730b6e9daeb669046a79e85f65625d8ae0,
  0x11e2a06954608976454f8fa5cde28a751180650b21654dfecf268af6174314b,
  0xb0edfee1d31e4ae008859c4e99437b20dd511a7d89dd8e33839fc22a52ccc0,
  0x2fa00a2948548916723c751474b83edc52646369b177899ec447a0ce56d93c6,
  0x2e956d0f2272a8f7c86c4e10e6761c37a79b97510f2c6faf61a79d1b5b5bbe6,
  0x239417680f1d92de552f169547bf6f2e86fd3f233cfb951701e7c0af9aa580,
  0x1717b6fb6b6ce7208c0a585169195174d0804a4312a181280fa849c70255c35,
  0x1ed853bcefbd83e31542d0125f936eaf323b7c99bf078879282ac507da522e9,
  0x2550b78a183ed927953c540f685c4d54f9de82d65db149a90889adbba357932,
  0x68a2557f16d0872ebedc1aa3729d3558110e024291a6856b1986e73315de6a
]
def X (i : Fin 20) (j : Fin 25) : Nat := radixDigit 1024 (XData[i.val]!) j
def YData : Array Nat := #[
  0x1fa,
  0x387,
  0x10f,
  0xea,
  0x303,
  0x38f,
  0x65,
  0x1ea,
  0xe5,
  0x2d7,
  0x1a9,
  0x3be,
  0x369,
  0x1cf,
  0x79,
  0x32b,
  0x1e2,
  0x272,
  0x1c7,
  0x11d
]
def Y (i : Fin 20) (j : Fin 1) : Nat := radixDigit 1024 (YData[i.val]!) j
def RXData : Array Nat := #[
  0x120e92ea32589af50efa0547fee4eb8a3f2858de6e5a973c2e782d900200750,
  0x344f4106e785b4c3224d80558267399ee69995139f45653af046b48d3411507,
  0x3bb709835c82e4a0fb78a1a28fe8613aef15fcc07d62f424a5461f250676350,
  0x723767eb51ba0ec65d07338b5af9fcae6838f4c21fd4da6452112debcb23d4,
  0x2cc9e45c4a80b671fcf7b1d8b884370736b8b644538492f4adef62832ad84d2,
  0x2f5be5046e90ed09f888f49749041ebf02acab2ba6ee1d472f467acfc20f5c0,
  0x16d36dfbcf5626117e793dbea48a8d240eeb7163d0e65f6cf3a203fb99c7609,
  0x1d0f4eeed6d9ff57e7d89fc9c1cc8676035c03064a50cf0e96b49e0a1bbec6e,
  0x2ec189cba692650103010eb478c6535b205f68cd2bf2ca0542087ee73bc3b4b,
  0x3e5dcaca2cd4db11fcd5a1f34f9f60eb0e7ad04dec9c5358b713b94181207ec,
  0x378d348fc5e5ff2c50f2ae59f4dba730b6e9daeb669046a79e85f65625d8ae0,
  0x11e2a06954608976454f8fa5cde28a751180650b21654dfecf268af6174314b,
  0xb0edfee1d31e4ae008859c4e99437b20dd511a7d89dd8e33839fc22a52ccc0,
  0x2fa00a2948548916723c751474b83edc52646369b177899ec447a0ce56d93c6,
  0x2e956d0f2272a8f7c86c4e10e6761c37a79b97510f2c6faf61a79d1b5b5bbe6,
  0x239417680f1d92de552f169547bf6f2e86fd3f233cfb951701e7c0af9aa580,
  0x1717b6fb6b6ce7208c0a585169195174d0804a4312a181280fa849c70255c35,
  0x1ed853bcefbd83e31542d0125f936eaf323b7c99bf078879282ac507da522e9,
  0x2550b78a183ed927953c540f685c4d54f9de82d65db149a90889adbba357932,
  0x68a2557f16d0872ebedc1aa3729d3558110e024291a6856b1986e73315de6a
]
def RX (i : Fin 20) (j : Fin 25) : Nat := radixDigit 1024 (RXData[i.val]!) j
def RYData : Array Nat := #[
  0x1fa,
  0x387,
  0x10f,
  0xea,
  0x303,
  0x38f,
  0x65,
  0x1ea,
  0xe5,
  0x2d7,
  0x1a9,
  0x3be,
  0x369,
  0x1cf,
  0x79,
  0x32b,
  0x1e2,
  0x272,
  0x1c7,
  0x11d
]
def RY (i : Fin 20) (j : Fin 1) : Nat := radixDigit 1024 (RYData[i.val]!) j
def JData : Array Nat := #[
  0x6f532c72a9b3e0032ad9f5dced9816994e307f64662c7897
]
def J (i : Fin 1) (j : Fin 20) : Nat := radixDigit 1024 (JData[i.val]!) j
def FData : Array Nat := #[
  0x1bfc449845bc15d5ec5f6b936454679301e4a04c24623ddcc15,
  0x400f665aa967cdbb95daddc34a5a8ffc3d954446dec1b0ce71349,
  0x1000000e197a60b62811b6bbc9412a1684f71c6277490325053f377b,
  0x40000000b5c491d64e9d98c8fbd28bb5c26a27529627a7da2ccfd401e0,
  0x10000000000296e7eeb60be60ba29370caccd0b78a2e5a19ceafbe7e3e899
]
def F (i : Fin 5) (j : Fin 25) : Nat := radixDigit 1024 (FData[i.val]!) j
def freeI (i : Fin 19) : Fin 25 := ⟨6+i.val/1, by omega⟩
def freeJ (i : Fin 19) : Fin 1 := ⟨0+i.val%1, by omega⟩
def srcA (j : Fin 25) : Fin 25 := ⟨j.val/1, by omega⟩
def srcB (j : Fin 25) : Fin 1 := ⟨j.val%1, by omega⟩
def recvA (j : Fin 25) : Fin 25 := ⟨j.val/1, by omega⟩
def recvB (j : Fin 25) : Fin 1 := ⟨j.val%1, by omega⟩
def ANat (l : Fin 20) (u : Fin 19) : Nat := X l (freeI u)*Y l (freeJ u)
def BNat (j : Fin 25) (l : Fin 20) : Nat :=
  if h : l.val < 20 then RX ⟨l.val,h⟩ (recvA j)*RY ⟨l.val,h⟩ (recvB j)
  else if j.val=0 then 1 else 0
def SNat (j : Fin 25) (l : Fin 20) : Nat :=
  if h : l.val < 20 then X ⟨l.val,h⟩ (srcA j)*Y ⟨l.val,h⟩ (srcB j)
  else if j.val=0 then 1 else 0
def A0 := natRectMatrix 1009 ANat
def BT := natRectMatrix 1009 BNat
def JJ := natRectMatrix 1009 J
def FF := natRectMatrix 1009 F
def pAVData : Array Nat := #[
  0x0,
  0x1,
  0x2,
  0x3,
  0x4,
  0x5,
  0x6,
  0x7,
  0x8,
  0x9,
  0xa,
  0xb,
  0xc,
  0xd,
  0xe,
  0xf,
  0x10,
  0x11,
  0x12
]
def pAV (i : Fin 19) : Nat := pAVData[i.val]!
theorem pABound : ∀ i : Fin 19, pAV i < 20 := by decide +kernel
def pAFn (i : Fin 19) : Fin 20 := ⟨pAV i, pABound i⟩
theorem pAInj : Function.Injective pAFn := by
  have h : ∀ i j : Fin 19, pAFn i = pAFn j → i=j := by decide +kernel
  exact fun i j e => h i j e
def pA : Fin 19 ↪ Fin 20 := ⟨pAFn,pAInj⟩
def fAVData : Array Nat := #[
  0x13
]
def fAV (i : Fin 1) : Nat := fAVData[i.val]!
theorem fABound : ∀ i : Fin 1, fAV i < 20 := by decide +kernel
def fAFn (i : Fin 1) : Fin 20 := ⟨fAV i, fABound i⟩
theorem fAInj : Function.Injective fAFn := by
  have h : ∀ i j : Fin 1, fAFn i = fAFn j → i=j := by decide +kernel
  exact fun i j e => h i j e
def fA : Fin 1 ↪ Fin 20 := ⟨fAFn,fAInj⟩
def pBVData : Array Nat := #[
  0x0,
  0x1,
  0x2,
  0x3,
  0x4,
  0x5,
  0x6,
  0x7,
  0x8,
  0x9,
  0xa,
  0xb,
  0xc,
  0xd,
  0xe,
  0xf,
  0x10,
  0x11,
  0x12,
  0x13
]
def pBV (i : Fin 20) : Nat := pBVData[i.val]!
theorem pBBound : ∀ i : Fin 20, pBV i < 25 := by decide +kernel
def pBFn (i : Fin 20) : Fin 25 := ⟨pBV i, pBBound i⟩
theorem pBInj : Function.Injective pBFn := by
  have h : ∀ i j : Fin 20, pBFn i = pBFn j → i=j := by decide +kernel
  exact fun i j e => h i j e
def pB : Fin 20 ↪ Fin 25 := ⟨pBFn,pBInj⟩
def fBVData : Array Nat := #[
  0x14,
  0x15,
  0x16,
  0x17,
  0x18
]
def fBV (i : Fin 5) : Nat := fBVData[i.val]!
theorem fBBound : ∀ i : Fin 5, fBV i < 25 := by decide +kernel
def fBFn (i : Fin 5) : Fin 25 := ⟨fBV i, fBBound i⟩
theorem fBInj : Function.Injective fBFn := by
  have h : ∀ i j : Fin 5, fBFn i = fBFn j → i=j := by decide +kernel
  exact fun i j e => h i j e
def fB : Fin 5 ↪ Fin 25 := ⟨fBFn,fBInj⟩
def pSVData : Array Nat := #[
  0x0,
  0x1,
  0x2,
  0x3,
  0x4,
  0x5,
  0x6,
  0x7,
  0x8,
  0x9,
  0xa,
  0xb,
  0xc,
  0xd,
  0xe,
  0xf,
  0x10,
  0x11,
  0x12,
  0x13
]
def pSV (i : Fin 20) : Nat := pSVData[i.val]!
theorem pSBound : ∀ i : Fin 20, pSV i < 25 := by decide +kernel
def pSFn (i : Fin 20) : Fin 25 := ⟨pSV i, pSBound i⟩
theorem pSInj : Function.Injective pSFn := by
  have h : ∀ i j : Fin 20, pSFn i = pSFn j → i=j := by decide +kernel
  exact fun i j e => h i j e
def pS : Fin 20 ↪ Fin 25 := ⟨pSFn,pSInj⟩
theorem coverA : ∀ n : Fin 20, (∃ u, pA u=n) ∨ ∃ w, fA w=n := by decide +kernel
theorem coverB : ∀ n : Fin 25, (∃ u, pB u=n) ∨ ∃ w, fB w=n := by decide +kernel
end RectangularH3.FBOriginalV24.FBCertPair04
