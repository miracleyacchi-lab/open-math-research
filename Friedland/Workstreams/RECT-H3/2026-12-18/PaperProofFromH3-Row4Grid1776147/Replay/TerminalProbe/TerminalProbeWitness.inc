namespace RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
open RectangularH3.SmallWide.Paired186

/-- The generated label pair necessarily uses the terminal-band branch. -/
theorem terminal_probe_exact :
    (rawLabels (17 : Fin 46))[16]! = some 687 ∧
    (thirdLabels (17 : Fin 46))[16]! = 689 ∧
    rawBands.candidate 689 = (14 : Fin 16) ∧
    rawBands.terminalRule (0 : Fin 16) (14 : Fin 16) 687 689 ∧
    ¬ rawBands.coreRule (0 : Fin 16) (rawBands.leading (14 : Fin 16)) 687 689 ∧
    ¬ rawBands.tailRule (0 : Fin 16) (rawBands.tail (14 : Fin 16)) 687 689 := by
  decide +kernel

#print axioms terminal_probe_exact
end RectangularH3.SmallWide.Paired186.InputA16B78C139.R0
