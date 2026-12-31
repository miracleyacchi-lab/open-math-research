import pathlib,json,zipfile,hashlib,datetime,re
p=pathlib.Path(__file__).resolve().parent
prev=p.parent/'checkpoint-v22-index742'/'H3-DOT-2039-RESTORE-INDEX-v22.json'
d=json.loads(prev.read_text())
d['schema']='h3-dot-2039-unified-restore-index-v23'
d['created_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
d['pinned_head']='74d9bce29926663ecc9559b1764a9ad86d1ac550';d['checkpoint_tree_sha']='b2624a8388e685c58e994f7847ed233e7974a2cc'
d['status']='Through checkpoint858. Exact F1275 iff Box193 PostDPFA2039 and Box193 PostDPFBMinusRow1252039: row125 (25,25,125;452) actual unconditional original GridSpan and paid. Official1275 H3 iff R and F unchanged. Other FB row124/154 exact conditional local witness obligations. R219 all fixed local determinant witnesses and actual adjugate, row, tail, cancellation and perturbation action lemmas accepted; localFill remains. R192 physical owner000/001, R207 physical owner000/001 and owner002 partial accepted. No whole FA/FB/F/H3. Full offline restoration not performed.'
added=[]
for f in sorted(p.glob('delta-*.json'),key=lambda x:int(x.stem.split('-')[1])):
 for row in json.loads(f.read_text()):
  n=row['path'];ptr=row['pointer'];z=re.search(r'([^\s]+\.zip) SHA256 ([a-f0-9]{64}); Library ID ([^.;\s]+)',ptr);assert z,(n,ptr)
  fp=n+'/'+z[1];assert len([b for b in row['blobs'] if b['path']==fp])==1
  d['archives'].append({'name':z[1],'sha256':z[2],'library_file_id':z[3],'pointer':n+'/ARCHIVE.txt','git_archive_path':fp})
  d['pointers'][n+'/ARCHIVE.txt']=ptr;d['git_blobs'].extend(row['blobs']);added.append(int(re.match(r"\d+",n)[0]))
assert added==list(range(743,859))
d['notes']+='\nV23 adds 116 checkpoints 743–858 exact Git metadata/pointers pinned at 74d9bce; prior indexes retained. Actual row125 paid and precision F1275 residual trim, R219 local determinant witnesses and true local read. No unconditional whole FA/FB/F/H3. Full offline not performed.'
out=p/'H3-DOT-2039-RESTORE-INDEX-v23.json';out.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
zfile=p/'H3_DOT2039_RestoreIndex_v23.zip'
with zipfile.ZipFile(zfile,'w',zipfile.ZIP_DEFLATED) as z:
 z.write(out,out.name);z.write(__file__,'extend_index_v23.py')
 for f in sorted(p.glob('delta-*.json')):z.write(f,f.name)
 z.writestr('SHA256SUMS',hashlib.sha256(out.read_bytes()).hexdigest()+'  '+out.name+'\n')
with zipfile.ZipFile(zfile) as z:assert z.testzip() is None
print(len(d['archives']),len(d['git_blobs']),zfile.stat().st_size,hashlib.sha256(zfile.read_bytes()).hexdigest())
