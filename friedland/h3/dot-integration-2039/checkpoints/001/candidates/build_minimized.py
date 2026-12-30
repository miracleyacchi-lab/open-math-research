"""Read-only input extraction; create candidate Lean generators in this isolated dir.
No Lean process is launched. All generated code must be audited/replayed.
"""
from pathlib import Path
import hashlib, re, json
PACK=Path("/workspace/scratch/2ad3bf610b58/h3-dot-2039/friedland/h3/recovery-20261230/U2-2039/unpacked")
OUT=Path("/tmp/h3-dot-integration-audit")
source=PACK/"work/run/JoinV1306.lean"
raw=source.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="e6a886b22b2c762a58ade4316a21d89c127d1b366e396d3185f0cb95a8311747"
s=raw.decode()
pre=s[:s.index("def main : IO Unit := do")]
setup=s[s.index("def main : IO Unit := do"):s.index("  let localProofs:=")]
prefix="RectangularH3.SmallW.Raw."
red="RectangularH3.Reduction980."
uni="RectangularH3.Unified269."
stages=[
 ("Mid1293A5","JoinedV1270",["LongAA1289"],
  [prefix+"MediumAA.fiveLong",prefix+"MediumAA.five77"],""),
 ("Mid1293A6","Mid1293A5",["LongAA1290"],
  [prefix+"MediumAA.sixLong",prefix+"MediumAA.six55"],""),
 ("Mid1293A7","Mid1293A6",["LongAA1291"],
  [prefix+"SevenAA.sevenLong",prefix+"MediumAA.seven37"],""),
 ("FiniteEq1306Only","Mid1293A7",["SmallAA1293","BoxAA1306"],
  [prefix+"whole1293",red+"two1306"],
  """
  let cells:=mkConst `RectangularH3.SmallW.Raw.whole1293
  env ← certify env `RectangularH3.Unified269.midReady1306
    (mkConst `RectangularH3.Reduction980.midPort1293) cells
  env ← certify env `RectangularH3.Unified269.finiteEq1306
    (mkApp2 (mkConst `Iff) (mkConst `RectangularH3.Reduction980.finite1275) (mkConst `RectangularH3.Reduction980.finite1293))
    (mkApp (mkConst `RectangularH3.Reduction980.two1306) (mkConst `RectangularH3.Unified269.midReady1306))
  axiomsOf env `RectangularH3.Unified269.midReady1306
  axiomsOf env `RectangularH3.Unified269.finiteEq1306
  """),
 ("Pay1314A5","FiniteEq1306Only",["ThinAA1310"],
  [prefix+"MediumAA.below5"],""),
 ("Pay1314A6","Pay1314A5",["MiddleAA1311","WidthAA1312"],
  [prefix+"six71",prefix+"MediumAA.below6",prefix+"sixMiddle",prefix+"SharedBB.allSix"],""),
 ("Pay1314A7","Pay1314A6",["MiddleAA1311","WidthAA1313"],
  [prefix+"seven37Full",prefix+"sevenMiddle",prefix+"SharedBB.allSevenExtra"],""),
 ("FiniteEq1315Only","Pay1314A7",["PayAA1314","BoxAA1315"],
  [prefix+"whole1314",red+"two1315"],
  """
  let pay:=mkConst `RectangularH3.SmallW.Raw.whole1314
  env ← certify env `RectangularH3.Unified269.ready1315_proved
    (mkConst `RectangularH3.Reduction980.ready1315) pay
  env ← certify env `RectangularH3.Unified269.finiteEq1315
    (mkApp2 (mkConst `Iff) (mkConst `RectangularH3.Reduction980.finite1293) (mkConst `RectangularH3.Reduction980.finite1315))
    (mkApp (mkConst `RectangularH3.Reduction980.two1315) (mkConst `RectangularH3.Unified269.ready1315_proved))
  axiomsOf env `RectangularH3.Unified269.ready1315_proved
  axiomsOf env `RectangularH3.Unified269.finiteEq1315
  """)]
def names(xs): return "["+",".join("`"+x for x in xs)+"]"
hashes={}
for name,parent,mods,roots,body in stages:
 text=(pre.replace('fileName:="JoinV1306.lean"',f'fileName:="{name}.lean"')+
       setup.replace('{module:=`JoinedV1270}',f'{{module:=`{parent}}}')
       .replace('let mut stack:List Name:=[`BoxAA1306,`SmallAA1293]',
                "let mut stack:List Name:="+names(mods))
       .replace('setMainModule `JoinedV1306',f'setMainModule `{name}')+
       "  let roots : List Name := "+names(roots)+"\n"
       "  for n in roots do\n"
       '    IO.println s!"checking {n}"\n'
       "    (← IO.getStdout).flush\n"
       "    env ← insertAll db env n\n"
       "    axiomsOf env n\n"+
       (body.rstrip()+"\n" if body else "")+
       f'  writeModule env "{name}.olean" false\n'
       f'  IO.println "Module saved: {name}"\n'
       "  (← IO.getStdout).flush\n")
 out=OUT/(name+".lean")
 out.write_text(text)
 hashes[out.name]=hashlib.sha256(out.read_bytes()).hexdigest()
(OUT/"candidate-sha256.json").write_text(json.dumps(hashes,indent=2)+"\n")
print(json.dumps(hashes,indent=2))
