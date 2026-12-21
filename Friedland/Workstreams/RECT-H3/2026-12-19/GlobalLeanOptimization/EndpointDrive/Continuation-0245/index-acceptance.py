from pathlib import Path
import csv, hashlib, json, re
root = Path(__file__).resolve().parent
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def metrics(p):
    s=p.read_text(errors='replace')
    for line in reversed(s.splitlines()):
        if line.lstrip().startswith('{'):
            try: t=json.loads(line)
            except json.JSONDecodeError: continue
            e=t.get('exit',t.get('exit_code'))
            if e is not None:
                assert int(e)==0,p
                return t.get('wallSeconds',t.get('elapsed_s','')),t.get('peakChildKiB',t.get('rss_kib',''))
    assert not re.search(r'\bexit=[1-9]\d*',s),p
    m=re.search(r'(?:real|wall|wall_seconds|elapsed_s)[ =:\t]+(\d+(?:\.\d+)?)',s)
    n=re.search(r'(?:peakKiB|rss_kib|Maximum resident set size[^:]*:)[ =:\t]+(\d+)',s)
    return (m[1] if m else '',n[1] if n else '')
rows=[]
for receipt in sorted(root.glob('*/**/*.accepted')):
    lane=root/receipt.relative_to(root).parts[0]
    entries=[]
    for line in receipt.read_text().splitlines()[:4]:
        want,name=line.split(maxsplit=1)
        candidates=[f for f in lane.rglob(Path(name).name) if f.is_file() and sha(f)==want]
        assert candidates,(receipt,want,name)
        entries.append(candidates[0])
    assert len(entries)==4,receipt
    rows.append([receipt.stem,*[str(p.relative_to(root)) for p in (receipt,*entries)],
                 *[sha(p) for p in entries],*metrics(entries[2]),*metrics(entries[3])])
with (root/'ACCEPTANCE.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow('module receipt source object strict kernel sourceSHA256 objectSHA256 strictSHA256 kernelSHA256 strict_s strict_peak_KiB kernel_s kernel_peak_KiB'.split())
    w.writerows(rows)
print(f'{len(rows)} exact paired receipts')
