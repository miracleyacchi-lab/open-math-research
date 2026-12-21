"""Keep the identical D8 packed words but make words, digit reads, and
scoped receipts separate from the monolithic aggregate OOM experiment."""
from sys import argv
from pathlib import Path
src=Path(argv[1]).read_text()
data=src[:src.index('private theorem words_mask')]
data+='''private abbrev flat : (Fin 13 × Fin 38) ≃ Fin 494 := finProdFinEquiv

def pairBasisWord (q : Fin 13 × Fin 38) : Nat := word (flat q)

def pairBasisDigit (q : Fin 13 × Fin 38) (k : Fin 57) : Nat := digit (flat q) k

def pairBasis : Matrix (Fin 13 × Fin 38) (Fin 57) (ZMod 1009) :=
  fun k j => (pairBasisDigit k j : ZMod 1009)

theorem pairBasis_entry (q : Fin 13 × Fin 38) (k : Fin 57) :
    pairBasis q k = (pairBasisDigit q k : ZMod 1009) := rfl

theorem pairBasisWord_checked (q : Fin 13 × Fin 38)
    (h : pairBasisWord q &&& bandWideMask1139 57 = pairBasisWord q) :
    pack (2^32) (List.ofFn (pairBasisDigit q)) = pairBasisWord q ∧
      ∀ k, pairBasisDigit q k < 1024 := band_read_wide_mask1139 h

theorem pairBasisWord_zero_zero_checked :
    pack (2^32) (List.ofFn (pairBasisDigit (0,0))) = pairBasisWord (0,0) ∧
      ∀ k, pairBasisDigit (0,0) k < 1024 := by
  apply pairBasisWord_checked
  decide +kernel

#print axioms pairBasisWord_checked
#print axioms pairBasisWord_zero_zero_checked
end RectangularH3.LowDeficit.BAND.D8WidePair1139
'''
Path(argv[2]).write_text(data)
