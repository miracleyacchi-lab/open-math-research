import pathlib,json,zipfile,hashlib,datetime,re
p=pathlib.Path(__file__).resolve().parent
prev=p.parent/'checkpoint-v24-index959'/'H3-DOT-2039-RESTORE-INDEX-v24.json'
d=json.loads(prev.read_text())
d['schema']='h3-dot-2039-unified-restore-index-v25'
d['created_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
d['pinned_head']='e4de41a656b2a1c1f80bc571227514dd364d1eae';d['checkpoint_tree_sha']='4dfe1c6c55447fe679fa55b9639e7fe0205b0033'
d['status']='Through checkpoint985. Official exact F1275 iff excludes FA widths13x21,13x22 and FB rows124,125. W13x13 original incidence 15 unconditional grids all4 actual but selected official graft pending. Exact 95–97 official rank band all4. FB row154 original pair8,10,11 actual; pair9 core/coords actual and additional local type/linter repairs ongoing. No whole FA/FB/F/H3. Original R219 separate-dir restore actual; full offline not performed.'
added=[]
for f in sorted(p.glob('delta-*.json'),key=lambda x:int(x.stem.split('-')[1])):
 for row in json.loads(f.read_text()):
  n=row['path'];ptr=row['pointer'];z=re.search(r'([^\s]+\.zip) SHA256 ([a-f0-9]{64}); Library ID ([^.;\s]+)',ptr);assert z,(n,ptr)
  fp=n+'/'+z[1];assert len([b for b in row['blobs'] if b['path']==fp])==1
  d['archives'].append({'name':z[1],'sha256':z[2],'library_file_id':z[3],'pointer':n+'/ARCHIVE.txt','git_archive_path':fp})
  d['pointers'][n+'/ARCHIVE.txt']=ptr;d['git_blobs'].extend(row['blobs']);added.append(int(re.match(r"\d+",n)[0]))
assert added==list(range(960,986))
d['notes']+='\nV25 adds 26 exact checkpoints 960–985, official FA width13x21/22 and FB124/125 combined F trim, 15 original W13x13 grids, 95–97 exact rank band, FB original Pair10/11 and Pair9 core/coords. Prior V24 retained. Full offline not performed.'
out=p/'H3-DOT-2039-RESTORE-INDEX-v25.json';out.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
zfile=p/'H3_DOT2039_RestoreIndex_v25.zip'
with zipfile.ZipFile(zfile,'w',zipfile.ZIP_DEFLATED) as z:
 z.write(out,out.name);z.write(__file__,'extend_index_v25.py')
 for f in sorted(p.glob('delta-*.json')):z.write(f,f.name)
 z.writestr('SHA256SUMS',hashlib.sha256(out.read_bytes()).hexdigest()+'  '+out.name+'\n')
with zipfile.ZipFile(zfile) as z:assert z.testzip() is None
print(len(d['archives']),len(d['git_blobs']),zfile.stat().st_size,hashlib.sha256(zfile.read_bytes()).hexdigest())
