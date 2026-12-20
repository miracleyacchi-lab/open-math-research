"""Regenerate Window0 checks without scanning the bottom-left block."""
from pathlib import Path
import re
import sys
target = Path(sys.argv[1])
for i in range(17,24):
    for suffix in ('AnLeft','AnRight','LaLeft','LaRight','Split'):
        leaf = target / f'BandWindow0Row16{suffix}.lean'
        data = leaf.read_text()
        data = data.replace('Row16',f'Row{i}').replace('row16',f'row{i}')
        data = re.sub(r'\b16\b', str(i), data)
        data = re.sub(r'win0_LA_corner1\b',f'win0_LA_corner{i-15}',data)
        data = data.replace('(ZMod 1009)) 1 ', f'(ZMod 1009)) {i-15} ')
        (target / f'BandWindow0Row{i}{suffix}.lean').write_text(data)
