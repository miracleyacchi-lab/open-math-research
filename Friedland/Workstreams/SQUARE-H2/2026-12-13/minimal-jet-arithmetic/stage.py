#!/usr/bin/env python3
"""Scratch-only split of existing literal jet data and checked arithmetic."""
import sys, subprocess
from pathlib import Path
dest=Path("ResearchVerification/Friedland/SquareH2")
pins=[{"path":"Friedland/Workstreams/SQUARE-H2/2026-12-13/sparse-jet-replay/SparseReplay1009.lean","blob":"d1efef70b02fe3a81f4fb035ef97738d985dba2e"},{"path":"ResearchVerification/Friedland/SatelliteJetTemplates.lean","blob":"306cf6ef97bc4e06baf04d87c7cfa98421ccb74a"},{"path":"Friedland/Workstreams/SQUARE-H2/2026-12-13/restricted-direct-jet/RestrictedDirectJet.lean","blob":"22dd9b04e2c7ee446b912010a720c79bc7c7ae3c"},{"path":"Friedland/Workstreams/SQUARE-H2/2026-12-13/sparse-jet-replay/SparseJetUnits.lean","blob":"5e8f2009f906039823393e640939c1a8e00528e2"}]
def read(p):
    src=Path(p["path"])
    blob=subprocess.check_output(["git","hash-object",str(src)],text=True).strip()
    assert blob==p["blob"],(src,blob,p["blob"])
    return src.read_text()
def between(s,a,b):
    return s[s.index(a):s.index(b,s.index(a))]
def write(name,s):
    p=dest/f"SimplifiedSubmission{name}.lean"
    assert not p.exists(),p
    p.write_text(s)
    print(p,p.stat().st_size)
sparse,jet,direct,traces=[read(p) for p in pins]
prefix="ResearchVerification.Friedland.SquareH2."
imp=lambda name:"import "+prefix+"SimplifiedSubmission"+name+"\n"
imports="""import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
"""
core=between(sparse,"namespace ResearchVerification","theorem complex_unit")
core=core.replace("abbrev F := ZMod 1009","abbrev F := ZMod 1009\n\ntheorem prime1009 : Nat.Prime 1009 := by decide +kernel")
core=core.replace("CompactElimination1009.prime1009","prime1009")
write("SparseArithmetic",imports+"\n"+core+"\n#print axioms check_zero\nend "+prefix+"SparseReplay1009\n")
jdata=between(jet,"namespace ResearchVerification","/-- Each dependency").replace("open SatelliteJetLift\n","")
write("JetData",imports+"\n"+jdata+"\nend ResearchVerification.Friedland.SatelliteJetTemplates\n")
head=between(direct,"namespace ResearchVerification","theorem direct_kept").replace("open Matrix SatelliteJetTemplates SatelliteJetPrefixApplication","open Matrix SatelliteJetTemplates")
ddata=between(direct,"def data0","/- Pilot proofs only.")
write("DirectJetData",imp("JetData")+head+ddata+"\nend "+prefix+"RestrictedDirectJet\n")
tr=between(traces,"namespace ResearchVerification","/- Individual exact")
write("JetTraceData",imp("SparseArithmetic")+imp("DirectJetData")+tr+"\nend "+prefix+"SparseJetUnits\n")
pilot=int(sys.argv[1])
assert pilot in range(12)
proof=f"""namespace {prefix}JetArithmeticChecks
open SparseReplay1009 RestrictedDirectJet SparseJetUnits
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : check (ofMatrix (directMinor data{pilot} sel{pilot})) sparseTrace{pilot}=true := by
  decide +kernel
#print axioms checked
end {prefix}JetArithmeticChecks
"""
write("JetArithmeticChecks",imp("JetTraceData")+proof)
geo=sparse[sparse.index("theorem complex_unit"):].replace("CompactElimination1009.prime1009","prime1009")
write("SparseReplay1009",imp("SparseArithmetic")+"import ResearchVerification.Friedland.SquareH2.CompactElimination1009\nnamespace "+prefix+"SparseReplay1009\nopen scoped BigOperators\n"+geo)
original_jet=Path(pins[1]["path"])
header=jet[:jet.index("namespace ResearchVerification")]
tail=jet[jet.index("/-- Each dependency"):]
original_jet.write_text(imp("JetData")+header+"namespace ResearchVerification.Friedland.SatelliteJetTemplates\nopen scoped BigOperators\nopen SatelliteJetLift\nvariable {h t j e f p : ℕ}\n"+tail)
direct_proof=between(direct,"theorem direct_kept","def data0")
write("RestrictedDirectJet",imp("DirectJetData")+"import ResearchVerification.Friedland.SatelliteJetPrefixApplication\nnamespace "+prefix+"RestrictedDirectJet\nopen Matrix SatelliteJetTemplates SatelliteJetPrefixApplication\nopen scoped BigOperators\nvariable {h t j e f p : ℕ}\n"+direct_proof+"\nend "+prefix+"RestrictedDirectJet\n")
unit=f"""namespace {prefix}JetArithmeticChecks
open SparseReplay1009 RestrictedDirectJet SparseJetUnits
theorem unit : IsUnit ((directMinor data{pilot} sel{pilot}).map (Int.castRingHom ℂ)) :=
  complex_unit _ _ checked
#print axioms unit
end {prefix}JetArithmeticChecks
"""
write("JetArithmeticUnit",imp("JetArithmeticChecks")+imp("SparseReplay1009")+imp("RestrictedDirectJet")+unit)
