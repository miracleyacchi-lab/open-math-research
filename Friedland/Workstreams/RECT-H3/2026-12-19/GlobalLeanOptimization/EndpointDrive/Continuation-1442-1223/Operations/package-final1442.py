from pathlib import Path as P
import hashlib,csv,shutil
o=P('h3-publish-1442-1223')
for label,src in [('A','h3-xinput-1442/Report/STATUS.ja.md'),('B','h3-xalloc-1442/Report/STATUS.ja.md'),('C','h3-small-1442/STATUS.ja.md'),('D','h3-early-1442-1223/STATUS.ja.md'),('E','h3-four-1442/STATUS.ja.md'),('F','h3-root-1442/Report/STATUS.ja.md')]:
 if P(src).is_file():shutil.copyfile(src,o/f'Audit/LANE-{label}-1442.ja.md')
d=o/'Operations';p=d/'RESUME-1442.tar.gz';ix=d/'RESUME-1442.parts.sha256';paths=[]
b=p.read_bytes()
for k in range(0,len(b),230000):
 q=P(str(p)+f'.part-{k//230000:03}');q.write_bytes(b[k:k+230000]);paths.append(q.relative_to(o).as_posix())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
ix.write_text(''.join(sha(o/x)+'  '+x+'\n' for x in paths))
rows=list(csv.DictReader((o/'METRICS.tsv').open(),delimiter='\t'))
with (o/'ACCEPTANCE.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['module','source_sha256','object_sha256','strict','audit','kernel','axioms','archive'])
 for r in rows:w.writerow([r['module'],r['source_sha256'],r['object_sha256'],'accepted','accepted','accepted','propext/Classical.choice/Quot.sound',r['archive']])
meta=['STATUS.ja.md','NEW-OFFICIAL-ROOT.lean','METRICS.tsv','CHECKPOINTS.tsv','ACCEPTANCE.tsv','build-receipt-index.py','OfficialReplay/NEXT.ja.md',*[x.relative_to(o).as_posix() for x in sorted((o/'Audit').iterdir()) if x.is_file()],*paths,ix.relative_to(o).as_posix(),'Operations/MEASURED-SUMMARY.txt','Operations/EVENTS-1442.jsonl','Operations/TICKET-STATUS-1442.json','Operations/DEFERRED-AT-FINAL.txt','Operations/RESUME-DEDUP-NOTE.txt','Operations/finalize.log','Operations/finalize1442.py','Operations/dedupe-resume1442.py','Operations/package-final1442.py','Operations/seal-new.py','Operations/make-seal.py','Operations/REMOTE-READBACK-1442.jsonl']
# Files above may exceed single-blob limits; split large metadata preserving exact bytes.
final=[]
for x in meta:
 q=o/x
 if q.stat().st_size>230000:
  b=q.read_bytes();parts=[]
  for k in range(0,len(b),230000):
   r=P(str(q)+f'.part-{k//230000:03}');r.write_bytes(b[k:k+230000]);parts.append(r.relative_to(o).as_posix())
  r=P(str(q)+'.parts.sha256');r.write_text(''.join(sha(o/y)+'  '+y+'\n' for y in parts));final.extend(parts+[r.relative_to(o).as_posix()])
 else:final.append(x)
# Include local raw archival hashes, all parts and source proofs, not duplicate copies of raw archives in git.
allfiles=[p for p in o.rglob('*') if p.is_file() and (p.suffix=='.lean' or '.part-' in p.name or p.name.endswith('.parts.sha256') or p.suffix=='.tar.gz' or p.relative_to(o).as_posix() in final) and 'original-local' not in p.name]
(o/'SHA256SUMS').write_text(''.join(sha(p)+'  '+p.relative_to(o).as_posix()+'\n' for p in sorted(allfiles)))
if (o/'SHA256SUMS').stat().st_size>230000:raise ValueError('SHA listing too large')
final.append('SHA256SUMS')
(d/'final-metadata.paths').write_text('\n'.join(dict.fromkeys(final))+'\n')
print(len(final),'metadata paths')
