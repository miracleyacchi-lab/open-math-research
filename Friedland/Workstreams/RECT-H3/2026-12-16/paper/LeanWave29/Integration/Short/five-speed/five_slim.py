"""Proof-preserving shape rewrite for unverified source candidates.

Use the unmodified base generator first.  Only noncomputable annotations
and (where selected) a more compact expression for identical literals
are changed. All arithmetic propositions still require kernel checking.
"""
from pathlib import Path
import sys
for tag in sys.argv[1:]:
    assert not Path(f'checked-five-{tag}').exists()
    ids=Path(f'five-{tag}.order').read_text().split()
    for mid in ids:
        f=Path(mid+'.lean')
        if not f.is_file() or Path('logs',mid+'.ok').is_file():continue
        t=f.read_text().replace('private def ', 'private noncomputable def ').replace('\ndef D','\nnoncomputable def D')
        if tag in ('10-154-155','10-133-136','12-120-124','12-139-141'):
            t=t.replace('import OrbitQuinaryTree28','import OrbitCompactFive28').replace('quinary_tree%','compact5_tree%')
        f.write_text(t)
