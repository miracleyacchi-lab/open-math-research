"""Reproduce local proof-body test, separate from the upstream import build.
Use only with an upstream checkout containing the pin-checked files."""
from pathlib import Path as P
from hashlib import sha256
import sys
folder=P(sys.argv[1])
def read(rel,want):
    p=folder/rel
    assert sha256(p.read_bytes()).hexdigest()==want
    return p.read_text()
q='Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1'
par='R_'+q.replace('.','_')
ref=read('reductions/'+q+'.lean','858f134ecae5f9860f16c69175f5661d01734cfd57ba91322e2d45adc0f443db')
h2=ref[ref.index('def H2 : Prop :='):ref.index('\n\ntheorem main : H1 → H2 →')]
anc=read('reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.lean',
    'beb604cf5512f5e885450ddda49776ec3c9c42b76132189cd75c14d43eaf9772')
start=anc.index('theorem bounded_of_witness')
thm=anc[start:anc.index(' := by',start)]
header='import OMAReductions.'+par+'\nimport Mathlib\n'
submission=P('reductions')/(q+'.H2.R1.lean')
source=submission.read_text()
assert source.startswith(header)
body=source[len(header):]
local='''import GridBase
import Mathlib.Algebra.Order.Floor.Div

open scoped Nat BigOperators
namespace CriticalReduction
'''+thm+''' :=
  ResearchVerification.Friedland.BoundedGrid.bounded_of_witness h
end CriticalReduction

namespace OMA.'''+par+'\n'+h2+'\nend OMA.'+par+'\n'+body+'\n#print axioms OMA.'+par+'_H2_R1.main\n'
print(local,end='')
