import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Part3PackedData
import ResearchVerification.Friedland.SquareH2.EvenSeeded10_16Shape3
import ResearchVerification.Friedland.SquareH2.PackedChunkedRows1009

/-! The retained compact witness is checked directly. No global equality
of two expanded representations of the factors is required. -/
namespace ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
open Matrix PackedRectangular1009
open EvenSeededReduced EvenLiteralCertificate EvenReducedCertificate ReducedCompactFactors

def fastA : Matrix (Fin 108) (Fin 108) ℤ :=
  fastMinor literalLayout fastData 3 (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

theorem fastA_eq : A=fastA := by
  unfold A compactData
  rw [layout_eq]
  exact minor_eq literalLayout fastData 3
    (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ownRows (j : Fin 16) :
    j.val < fastData.own.size →
      owner literalLayout (ownAt fastData (by decide : 0 < 64) j) = 3 ∧
      xInt literalLayout fastData.factors 3 (ownAt fastData (by decide : 0 < 64) j) 0 = 1 ∧
      fastYRows[(ownAt fastData (by decide : 0 < 64) j).val]?.getD 0 = 1009^j.val ∧
      fastZRows[(ownAt fastData (by decide : 0 < 64) j).val]?.getD 0 = 1009^j.val := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem unitDigits (j : Fin 16) :
    ∀ l : Fin 16, (((1009^j.val / 1009^l.val) % 1009 : ℕ) : ℤ) =
      (if l=j then 1 else 0) := by
  fin_cases j <;> decide +kernel

theorem compactNormalized : normalized (layout plan) compactData 3 64 16 (by decide) := by
  rw [layout_eq]
  apply (normalized_iff literalLayout fastData 3 (by decide : 0 < 64) fastY fastZ).mpr
  intro j hj
  obtain ⟨ho,hx,hy,hz⟩ := ownRows j hj
  refine ⟨ho,hx,?_⟩
  intro l
  constructor
  · unfold fastY packedFactor
    rw [hy]
    exact unitDigits j l
  · unfold fastZ packedFactor
    rw [hz]
    exact unitDigits j l

/-- The coverage proposition does not read either long factor array.
Erase those fields generically before comparing the concrete shapes. -/
private theorem covers_without_long_factors (L : Layout) (D : ReducedData)
    (b : ℕ) (hr : 0 < 64) (hm : 0 < 16) :
    covers (r:=64) (m:=16) L
      { D with factors := { D.factors with yy := #[], zz := #[] } } b hr hm ↔
      covers (r:=64) (m:=16) L D b hr hm := Iff.rfl

set_option maxRecDepth 10000 in
theorem compactCovers : covers (r:=64) (m:=16) (layout plan) compactData 3
    (by decide) (by decide) := by
  rw [layout_eq]
  apply (covers_iff literalLayout fastData 3
    (by decide : 0 < 64) (by decide : 0 < 16) fastY fastZ).mpr
  have hshape : fastData =
      { d3 with factors := { d3.factors with yy := #[], zz := #[] } } := rfl
  rw [hshape,covers_without_long_factors]
  have h := ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.covers3
  rw [layout_eq] at h
  change covers (r:=64) (m:=16) literalLayout d3 3
    (by decide) (by decide) at h
  exact h

#print axioms compactNormalized
#print axioms compactCovers
def fastChunk (b : Fin 7) (k : Fin 16) : Fin 108 :=
  ⟨(16*b.val+k.val)%108,Nat.mod_lt _ (by decide)⟩

theorem fastCode_of_chunks (c : ℕ) (f g : Fin 108 → ℕ)
    (hc : c=PackedProduct.packNat (base 108) g)
    (h : ∀ b : Fin 7,∀ k : Fin 16,f (fastChunk b k)=g (fastChunk b k)) :
    c=PackedProduct.packNat (base 108) f := by
  have he : f=g := by
    funext j
    let b : Fin 7 := ⟨j.val/16,by have hj := j.isLt; omega⟩
    let k : Fin 16 := ⟨j.val%16,Nat.mod_lt _ (by decide)⟩
    have H : fastChunk b k=j := by
      apply Fin.ext
      change (16*(j.val/16)+j.val%16)%108=j.val
      rw [Nat.div_add_mod,Nat.mod_eq_of_lt j.isLt]
    simpa only [H] using h b k
  rw [he]
  exact hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fastCode_list : List.ofFn code=codes.toList :=
  PackedChunkedRows1009.ofFn_getD 108 codes (by decide +kernel)

#print axioms fastA_eq
#print axioms fastCode_of_chunks
#print axioms fastCode_list
end ResearchVerification.Friedland.SquareH2.EvenSeeded10_16.Part3
