import json,re,statistics
from pathlib import Path
p=Path('/tmp/h3-conn');out=[]
for x in sorted((p/'src').glob('G29DirectTile0A0*Canonical.lean')):
 base=x.stem[:-9]
 inputs=[]
 for tag in ('Numeric','Factors','Read','Final','Canonical'):
  for ext in ('strict','kernel'):
   f=p/'logs'/f'{base}{tag}.{ext}'
   if f.exists() and (m:=re.fullmatch(r'wall=([.\d]+) peakKiB=(\d+) exit=0\s*',f.read_text())):inputs.append((float(m[1]),int(m[2])))
 if len(inputs)==10:
  out.append(dict(tile=base,seconds=sum(i[0] for i in inputs),strict_seconds=sum(i[0] for i in inputs[::2]),kernel_seconds=sum(i[0] for i in inputs[1::2]),mem_kib=max(i[1] for i in inputs),
  source_bytes=sum((p/'src'/f'{base}{t}.lean').stat().st_size for t in ('Numeric','Factors','Read','Final','Canonical'))))
raw=sum((p/'src'/f'G29Canonical{t}Tape{k}.lean').stat().st_size for k in (0,1) for t in ('Lower','Upper'))
gz=sum(Path(f'/tmp/G29Canonical{t}Tape{k}.lean.gz').stat().st_size for k in (0,1) for t in ('Lower','Upper'))
res=dict(samples=out,actual_tapes_raw_bytes=raw,actual_tapes_gzip_bytes=gz,med_seconds=statistics.median(x['seconds'] for x in out),min_seconds=min(x['seconds'] for x in out),max_seconds=max(x['seconds'] for x in out),max_mem_kib=max(x['mem_kib'] for x in out),med_source_bytes=statistics.median(x['source_bytes'] for x in out))
print(json.dumps(res,indent=2))
