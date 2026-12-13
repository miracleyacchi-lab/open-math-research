"""Derive the low-import arithmetic checks from the current staged source files."""
from pathlib import Path
import re
out=Path('arithmetic')
out.mkdir(exist_ok=True)
jet=Path('Triples.lean').read_text()
cards=Path('Cards.lean').read_text()
generic=Path('SReplay.lean').read_text()
sparse=Path('Sparse.lean').read_text()
def before(src,a,b):
    i=src.index(a)
    return src[i:src.index(b,i)]
ns='ResearchVerification.Friedland.'
sq=ns+'SquareH2.'
imports='''import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
'''
core=before(generic,'namespace ResearchVerification','theorem complex_unit').replace('abbrev F := ZMod 1009','abbrev F := ZMod 1009\n\ntheorem prime1009 : Nat.Prime 1009 := by decide +kernel').replace('CompactElimination1009.prime1009','prime1009')
jdata=before(jet,"namespace ResearchVerification.Friedland.SatelliteJetTemplates","/-- Each dependency").replace("open SatelliteJetLift\n","")
head=before(cards,"namespace "+sq+"RestrictedDirectJet","theorem direct_kept").replace("open Matrix SatelliteJetTemplates SatelliteJetPrefixApplication","open Matrix SatelliteJetTemplates")
data=before(cards,"def data0","end "+sq+'RestrictedDirectJet')
tr=sparse[sparse.index('namespace '):]
cont=imports+'\nsection\n'+core+'\nend '+sq+'SparseReplay1009\nend\nsection\n'+jdata+'\nend '+ns+'SatelliteJetTemplates\nend\nsection\n'+head+data+'\nend '+sq+'RestrictedDirectJet\nend\n'+tr
(out/'FastData.lean').write_text(cont)
for i in range(12):
    (out/f'Fast{i}.lean').write_text(f"""import FastData
namespace {sq}JetArithmeticChecks
open SparseReplay1009 RestrictedDirectJet SparseJetUnits
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked{i} : check (ofMatrix (directMinor data{i} sel{i})) sparseTrace{i}=true := by
  decide +kernel
#print axioms checked{i}
end {sq}JetArithmeticChecks
""")
