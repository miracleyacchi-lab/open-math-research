#!/usr/bin/env python3
"""Generate separate certificates from the frozen, kernel-accepted colour-zero template."""
from contextlib import redirect_stdout
from io import StringIO
from json import loads
from pathlib import Path
import re, runpy, sys
previous = Path(sys.argv[1])
stage = Path(sys.argv[2])
stdout = StringIO()
with redirect_stdout(stdout):
    data = runpy.run_path(str(previous / "generate-certificate.py"))
literal = loads(stdout.getvalue())
assert literal == loads((previous / "certificate.json").read_text())
template = (previous / "src/Case3aD9Color0Cert1015.lean").read_text()
def arr(A):
    return "#[" + ",".join("#[" + ",".join(map(str,row)) + "]" for row in A) + "]"
for g in range(1,10):
    result = template
    for name, matrix in [("inverseData0",literal["inverseData"][g]),("residueData0",data["mat"](g))]:
        result,n = re.subn(r"^def "+name+r" : Array \(Array ℕ\) := .*",
                            "def "+name+" : Array (Array ℕ) := "+arr(matrix),
                            result,flags=re.M)
        assert n == 1
    result=re.sub(r"\b(inverseData|residueData|invNum|small|inverse|intDot|raw_residue|dot_residue|inverse_entry|scaled_injective)0\b",
                  lambda m: m[1]+str(g), result)
    result=re.sub(r"\b(raw|scaled) 0\b",lambda m: m[1]+" "+str(g),result)
    dst=stage / ("src/Case3aD9Color"+str(g)+"Cert1015.lean")
    dst.write_text(result)
