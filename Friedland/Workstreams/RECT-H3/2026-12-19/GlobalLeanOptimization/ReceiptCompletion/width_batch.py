"""Non-exhaustive kernel benchmark over edge and well-separated actual widths."""
import pathlib,sys
p=pathlib.Path(sys.argv[1])
# 25x77 is in the independently executed singleton-width test.
widths=[(25,76),(25,99),(31,55),(36,102),(42,139),(47,187)]
names=[]
for i,(a,b) in enumerate(widths):
 name=f'CenteredPairedWidthBatch{i:02}';names.append(name)
 (p/f'{name}.lean').write_text(f'''import CenteredPairedDomain
namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000
theorem ok_{a}_{b} : checkWidth {a} {b}=true := by decide +kernel
theorem mass_{a}_{b} (c : Nat) (hd : pairedShape {a} {b} c=true)
    (s : Int) (hs : 0≤s ∧ s<(envelopeFor {a} {b} c).a)
    (hgs : (envelopeFor {a} {b} c).g∣s) :
    let e := envelopeFor {a} {b} c
    ∃ rc, indexedReceipt receiptBins (e.phaseKey s)=some rc ∧
      keyOf rc=e.phaseKey s ∧ rc.packet.mass (e.phase s) :=
  paired_shape_mass_of_check {a} {b} c hd (paired_check_of_width {a} {b} c hd ok_{a}_{b}) s hs hgs
#print axioms mass_{a}_{b}
end RectangularH3.Centered.ResidueGridAudit
''')
print(' '.join(names))
