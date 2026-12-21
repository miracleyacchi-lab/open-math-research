"""Fuse unverified physical/normal-form checks in one guarded unit per row block."""
from pathlib import Path
E=[0,8,16,24,32,40,48,57]
ns='RectangularH3.D8Coordinate1522'
root=Path('.')
kernel=root/'D8CoordKernel1522.lean'
k=kernel.read_text()
for lo,hi in zip(E,E[1:]):
 if lo==0: continue
 tag=f'{lo}to{hi}'
 frm=root/f'D8CoordFormula{tag}1522.lean'
 blk=root/f'D8CoordBlock{tag}1522.lean'
 assert not (root/'log'/f'D8CoordBlock{tag}1522.accepted').exists()
 s=frm.read_text(); t=blk.read_text()
 start=s.index('theorem pivot_formula')
 tail=s[start:s.rindex(f'end {ns}')]
 assert 'import D8CoordFrame1522' not in t
 t='import D8CoordFrame1522\n'+t.replace(f'end {ns}',tail+f'end {ns}')
 blk.write_text(t)
 frm.unlink()
 k=k.replace(f'import D8CoordFormula{tag}1522\n','')
kernel.write_text(k)
