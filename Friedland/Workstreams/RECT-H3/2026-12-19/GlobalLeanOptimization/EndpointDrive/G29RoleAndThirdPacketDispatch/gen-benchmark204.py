from pathlib import Path
p=Path('/tmp/centered-next/src')
s=(p/'CenteredPaired204Selection.lean').read_text()
q='RectangularH3.Centered.FloorRoster.NewBand26_103_204'
prefix=s.split('private theorem capAll')[0]
common='''def capAt (g : Fin 26) : Bool :=
  actualRunCap (size 1651 (source false g)) (size 1651 (source true g))
    (slots g) (cap g) (dataRuns false g) (dataRuns true g)

def rowKey (g : Fin 26) :=
   (size 1651 (source false g), size 1651 (source true g),
    slots g, cap g, literalDiff (source false g), literalDiff (source true g),
    data false g, data true g)

theorem cap_of_key (g h : Fin 26) (e : rowKey g = rowKey h) :
    capAt g = capAt h := by
  simpa only [rowKey, capAt, dataRuns] using
    congrArg (fun k => actualRunCap k.1 k.2.1 k.2.2.1 k.2.2.2.1
      (ticketRuns k.2.2.2.2.1 false 0 0 k.2.2.2.2.2.2.1.1 ++
        ticketRuns k.2.2.2.2.1 false 0 0 k.2.2.2.2.2.2.1.2)
      (ticketRuns k.2.2.2.2.2.1 false 0 0 k.2.2.2.2.2.2.2.1 ++
        ticketRuns k.2.2.2.2.2.1 false 0 0 k.2.2.2.2.2.2.2.2)) e
'''
(p/'CenteredCap204BenchBase.lean').write_text(prefix+common+'\nend\nend '+q+'\n')
header='import CenteredCap204BenchBase\nnamespace '+q+'\nopen Histogram Packet\nset_option maxRecDepth 20000\nset_option maxHeartbeats 12000000\n'
(p/'CenteredCap204Direct.lean').write_text(header+'''theorem direct_cap204 : ∀ g : Fin 26, capAt g = true := by decide +kernel
#print axioms direct_cap204
end '''+q+'\n')
(p/'CenteredCap204Compressed.lean').write_text(header+'''
def representative (i : Fin 2) : Fin 26 := Fin.castLE (by decide) i
def chooseRep (i : Fin 26) : Fin 2 := ⟨i.val % 2, by omega⟩
theorem compressed_key204 : ∀ g : Fin 26, rowKey g = rowKey (representative (chooseRep g)) := by
  decide +kernel
theorem rep_cap204 : ∀ g : Fin 2, capAt (representative g) = true := by decide +kernel
theorem compressed_cap204 (g : Fin 26) : capAt g = true :=
  (cap_of_key _ _ (compressed_key204 g)).trans (rep_cap204 (chooseRep g))
#print axioms compressed_cap204
end '''+q+'\n')
