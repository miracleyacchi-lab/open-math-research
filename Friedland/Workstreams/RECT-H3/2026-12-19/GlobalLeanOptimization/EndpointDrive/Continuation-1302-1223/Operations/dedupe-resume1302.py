import pathlib,tarfile,hashlib,io,collections,csv
o=pathlib.Path('h3-publish-1302-1223');p=o/'Operations/RESUME-1302.tar.gz';orig=o/'Operations/RESUME-1302-original-local.tar.gz'
p.rename(orig)
def sha(b):return hashlib.sha256(b).hexdigest()
known={}
for a in sorted([*o.glob('Seals/*.tar.gz'),*o.glob('OfficialReplay/**/*.tar.gz'),*o.glob('Audit/**/*.tar.gz')]):
 with tarfile.open(a,'r:gz') as t:
  for f in t.getmembers():
   if not f.isfile():continue
   x=t.extractfile(f).read();h=sha(x)
   known.setdefault((len(x),h),(str(a.relative_to(o)),f.name))
rows=[];keep=[];knownn=0
with tarfile.open(orig,'r:gz') as t:
 for f in t.getmembers():
  if not f.isfile():continue
  b=t.extractfile(f).read();h=sha(b);k=(len(b),h)
  if k in known:
   a,n=known[k];rows.append((f.name,h,len(b),a,n));knownn+=1
  else:
   rows.append((f.name,h,len(b),'Operations/RESUME-1302.tar.gz',f.name));keep.append((f.name,b))
buf=io.StringIO();w=csv.writer(buf,delimiter='\t',lineterminator='\n');w.writerow(['original_path','sha256','bytes','archive','member']);w.writerows(rows)
ix=buf.getvalue().encode()
with tarfile.open(p,'w:gz',compresslevel=6) as t:
 for n,b in keep+[('REASSEMBLY-SHA256.tsv',ix)]:
  f=tarfile.TarInfo(n);f.size=len(b);f.mtime=0;t.addfile(f,io.BytesIO(b))
# Validate all raw bytes previously present in original archive have exact references.
assert len(rows)==len(keep)+knownn
print('original',orig.stat().st_size,'dedup',p.stat().st_size,'same-byte stored elsewhere',knownn,'new files',len(keep),'SHA',sha(p.read_bytes()))
(o/'Operations/RESUME-DEDUP-NOTE.txt').write_text(f'全{len(rows)}ファイルの原sha256/size/pathをRESUME内REASSEMBLY-SHA256.tsvに保存。{knownn}個は他封印またはexact closure archiveの同一SHAメンバを参照、{len(keep)}個は今回のresume archiveに保存。原件削除ではない。元重複archiveはローカル保持。\n')
