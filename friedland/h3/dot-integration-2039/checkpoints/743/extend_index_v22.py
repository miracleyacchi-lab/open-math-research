import pathlib,json,zipfile,hashlib,datetime,re
p=pathlib.Path(__file__).resolve().parent
prev=p.parent/'checkpoint-v21-index673'/'H3-DOT-2039-RESTORE-INDEX-v21.json'
d=json.loads(prev.read_text())
d['schema']='h3-dot-2039-unified-restore-index-v22'
d['created_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
d['pinned_head']='3e117cca209772ed2369d97ffdd7fd023603202c';d['checkpoint_tree_sha']='b6c87b96dc10d067ec8d4528c45b89dd74f6dc69'
d['status']='Through checkpoint742. Official1275 unchanged; no unconditional FA/FB/F/H3. Actual W13x22 75/76 exact iff219; W13x21 71/73. R192 original common radial chart and uniform owner generic actual, owner000 source-only as of742. R219 integer plan receiver conditions and actual local/tail matrix equalities verified, local geometry open. R207 two original actual physical owners. FB pair0 exact layout, scalar polynomial, slot span and per-group actual auxiliary target onto proofs; common tuple accepted after742, not counted here. Pair1 28 actual assertions. Full offline restoration not performed.'
added=[]
for f in sorted(p.glob('delta-*.json'),key=lambda x:int(x.stem.split('-')[1])):
 for row in json.loads(f.read_text()):
  n=row['path'];ptr=row['pointer'];z=re.search(r'([^\s]+\.zip) SHA256 ([a-f0-9]{64}); Library ID ([^.;\s]+)',ptr);assert z,(n,ptr)
  fp=n+'/'+z[1];assert len([b for b in row['blobs'] if b['path']==fp])==1
  d['archives'].append({'name':z[1],'sha256':z[2],'library_file_id':z[3],'pointer':n+'/ARCHIVE.txt','git_archive_path':fp})
  d['pointers'][n+'/ARCHIVE.txt']=ptr;d['git_blobs'].extend(row['blobs']);added.append(int(re.match(r"\d+",n)[0]))
assert added==list(range(674,743))
d['notes']+='\nV22 adds 69 checkpoints 674–742 exact Git metadata/pointers pinned at 3e117cca; prior indexes retained. Accepted R192 radial chart and uniform owner, R219 true actual local read, FB actual local geometry. No unconditional whole FA/FB/F/H3. Full offline not performed.'
out=p/'H3-DOT-2039-RESTORE-INDEX-v22.json';out.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
zfile=p/'H3_DOT2039_RestoreIndex_v22.zip'
with zipfile.ZipFile(zfile,'w',zipfile.ZIP_DEFLATED) as z:
 z.write(out,out.name);z.write(__file__,'extend_index_v22.py')
 for f in sorted(p.glob('delta-*.json')):z.write(f,f.name)
 z.writestr('SHA256SUMS',hashlib.sha256(out.read_bytes()).hexdigest()+'  '+out.name+'\n')
with zipfile.ZipFile(zfile) as z:assert z.testzip() is None
print(len(d['archives']),len(d['git_blobs']),zfile.stat().st_size,hashlib.sha256(zfile.read_bytes()).hexdigest())
