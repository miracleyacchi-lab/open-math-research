"""Extract a standalone prefix of the already checked R3.H1 source
from the pinned checker artifact. Only the ancestor import is omitted;
the prefix stops before the symbolic point-selection section. This is
a new research module and requires its own compilation/kernel replay.
"""
import hashlib,zipfile,sys
from pathlib import Path
z=Path(sys.argv[1]);out=Path(sys.argv[2])
assert hashlib.sha256(z.read_bytes()).hexdigest()=="de8adf6b7cb233d4d18f22493e7c485983e864f01398424616acbd4231734760"
with zipfile.ZipFile(z) as a:
 names=[x for x in a.namelist() if x.startswith("stage/proofs/") and x.endswith(".R3.H1.lean")]
 assert len(names)==1
 s=a.read(names[0])
 assert hashlib.sha256(s).hexdigest()=="46c3879034becfc04ee01ecfcfe15a9458106abb04c901a082302d23f8d15c20"
 t=s.decode()
 end=t.index("abbrev Param (a q h k : ℕ) := Point",t.index("theorem spans (D : Data ℂ"))
 p=t.split("\n",1)[1][:end-(t.index("\n")+1)]
 assert p.startswith("import Mathlib\n") and "OMA." not in p and "OMAReductions" not in p
 out.write_text(p+"end Complex\nend ResearchVerification.Friedland.SquareH2.LiteralParameterGlue\nend\n")
