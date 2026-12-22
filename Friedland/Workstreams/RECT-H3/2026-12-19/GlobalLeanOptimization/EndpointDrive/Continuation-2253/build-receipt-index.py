#!/usr/bin/env python3
"""Build the index from sealed source/object/strict/kernel receipts, not theorem reruns."""
import csv, hashlib, json, pathlib, re, sys, tarfile

def digest(b): return hashlib.sha256(b).hexdigest()
root = pathlib.Path(__file__).resolve().parent
seen = set()
with (root/'CHECKPOINTS.tsv').open('w') as fo, (root/'METRICS.tsv').open('w') as fm:
    out=csv.writer(fo,delimiter='\t',lineterminator='\n')
    mt=csv.writer(fm,delimiter='\t',lineterminator='\n')
    out.writerow(['archive','archive_sha256','bytes','receipt_count','modules'])
    mt.writerow(['archive','module','source_sha256','object_sha256','strict_log_sha256',
      'kernel_log_sha256','strict_s','strict_peak_kib','audit_s','audit_peak_kib',
      'kernel_s','kernel_peak_kib','named_audit_targets'])
    for path in sorted((root/'Seals').glob('*.tar.gz')):
        r=path.relative_to(root).as_posix()
        raw=path.read_bytes()
        with tarfile.open(path,'r:gz') as t:
            names=t.getnames()
            if 'BATCH.json' not in names: continue
            def read(n):
                q=t.extractfile(n)
                if q is None: raise RuntimeError((r,n))
                return q.read()
            m=json.loads(read('BATCH.json'))
            for n,sha in m['sha256'].items():
                assert digest(read(n))==sha,(r,n)
            mods=[]
            for row in m['modules']:
                module=pathlib.Path(row['source']).stem
                assert module not in seen,module
                seen.add(module)
                mods.append(module)
                s=read(row['strict']).decode()
                k=read(row['kernel']).decode()
                def measured(s):
                    return re.findall(r'wall=([0-9.]+) peakKiB=(\d+) exit=0',s)
                strict=measured(s)
                kernel=measured(k)
                axs=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
                assert axs and (kernel or f'replaying {module}' in k),(r,module)
                assert all(set(re.findall(r'[^,\s]+',a))-{'propext','Classical.choice','Quot.sound'}==set() for _,a in axs)
                audit=strict[1] if len(strict)>1 else ('','')
                mt.writerow([r,module,*(m['sha256'][row[a]] for a in ['source','object','strict','kernel']),
                  *(strict[0] if strict else ('','')),*audit,*(kernel[-1] if kernel else ('','')),','.join(dict.fromkeys(x for x,_ in axs))])
            out.writerow([r,digest(raw),len(raw),len(mods),','.join(mods)])
print(len(seen),'sealed distinct paired receipts (not a proof percentage)')
