import pathlib,json,glob,re,zipfile,hashlib,datetime
p=pathlib.Path(__file__).resolve().parent
prev=p.parent/'checkpoint-v16-index487'/'H3-DOT-2039-RESTORE-INDEX-v16.json'
d=json.loads(prev.read_text())
d['schema']='h3-dot-2039-unified-restore-index-v17'
d['created_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
d['pinned_head']='a10bf7ead5819a6c7dc7cbc65ec58b8faddfa16b'
d['checkpoint_tree_sha']='cfb1d000f397f6c0764d438cefb0acbc8772043b'
d['status']='Through checkpoint549. FA and FB full closure NOT achieved. QR original orbit generic accepted conditional on true local bank witnesses, 7/12 local keys, packed JV/FW key14/15 actual; R5 actual original Part producer from finite table evidence, exact literal tables pending; W13x13 separate guarded rank bands and JDirect source plans. Fixed finite1275 and official1275 unchanged. Claude owns U2. Complete offline restoration not executed.'
added=[]
for f in sorted(p.glob('delta-*.json'),key=lambda x:int(x.stem.split('-')[1])):
 for row in json.loads(f.read_text()):
  n=row['path']; ptr=row['pointer']
  z=re.search(r'([^\s]+\.zip) SHA256 ([a-f0-9]{64}); Library ID ([^.;\s]+)',ptr)
  assert z, (n,ptr)
  fp=n+'/'+z[1]; assert len([b for b in row['blobs'] if b['path']==fp])==1
  d['archives'].append({'name':z[1],'sha256':z[2],'library_file_id':z[3],'pointer':n+'/ARCHIVE.txt','git_archive_path':fp})
  d['pointers'][n+'/ARCHIVE.txt']=ptr
  d['git_blobs'].extend(row['blobs']);added.append(int(n))
assert added==list(range(488,550))
d['notes'] += '\nV17 includes all 62 checkpoints 488–549, exact remote Git tree and pointer metadata. No source-only candidate is counted as actual. Previous index and older recovery bases retained. Complete offline restore not executed; selected separate-dir actual import/type/standard3/K restore validated in checkpoint522.'
out=p/'H3-DOT-2039-RESTORE-INDEX-v17.json';out.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
zfile=p/'H3_DOT2039_RestoreIndex_v17.zip'
with zipfile.ZipFile(zfile,'w',zipfile.ZIP_DEFLATED) as z:
 z.write(out,out.name);z.write(__file__,'extend_index_v17.py')
 for f in sorted(p.glob('delta-*.json')):z.write(f,f.name)
 z.writestr('SHA256SUMS',hashlib.sha256(out.read_bytes()).hexdigest()+'  '+out.name+'\n')
with zipfile.ZipFile(zfile) as z:assert z.testzip() is None
print(len(d['archives']),len(d['git_blobs']),zfile.stat().st_size,hashlib.sha256(zfile.read_bytes()).hexdigest())
