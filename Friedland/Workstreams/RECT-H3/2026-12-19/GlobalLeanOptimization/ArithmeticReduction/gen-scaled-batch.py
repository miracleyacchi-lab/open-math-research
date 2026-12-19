from pathlib import Path
import sys
src=Path(sys.argv[1]); out=Path(sys.argv[2])
shapes=['B25_75_155','B31_93_190','B47_141_323']
imports='\n'.join(f'import {s}' for s in [*shapes,'CenteredDirectAudit','CenteredPrefixTableAudit'])
for n in [0,8,16]:
    blocks=[]
    for k in range(n):
        s=shapes[k%3]; g=k//3
        raw=(src/f'{s}Compact{g:02d}.lean').read_text()
        blocks.append(raw[raw.index('namespace '):].replace(
            f'RectangularH3.Centered.{s}\n',f'RectangularH3.Centered.{s}.Receipt{g}\n'))
    (out/f'CenteredScale{n:02d}.lean').write_text(imports+'\n\n'+'\n'.join(blocks))
