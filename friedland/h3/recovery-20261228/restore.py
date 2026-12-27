"""Run python3 restore.py in this folder. Existing outputs are only verified."""
from pathlib import Path
import hashlib
import tempfile
import os
root = Path(__file__).resolve().parent
count = 0
for manifest in sorted(root.glob('*.sha256')):
    for line in manifest.read_text(encoding='utf-8').splitlines():
        digest, name = line.split('  ', 1)
        if Path(name).name != name or name in ('.','..'):
            raise ValueError(name)
        target = root / name
        build = not target.exists()
        pieces = sorted(root.glob(name + '.part[0-9][0-9][0-9]')) if build else [target]
        if not pieces:
            raise FileNotFoundError(name)
        h = hashlib.sha256()
        with tempfile.NamedTemporaryFile(dir=root) as tmp:
            for i, p in enumerate(pieces):
                if build and p.name != f'{name}.part{i:03d}':
                    raise ValueError(f'Missing part {i} of {name}')
                with p.open('rb') as f:
                    for chunk in iter(lambda: f.read(1048576), b''):
                        h.update(chunk)
                        if build:
                            tmp.write(chunk)
            if h.hexdigest() != digest:
                raise ValueError(f'SHA256 mismatch for {name}')
            if build:
                tmp.flush()
                os.link(tmp.name, target)
        print('OK', name)
        count += 1
print('Verified', count, 'files')
