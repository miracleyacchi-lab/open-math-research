import pathlib,json,zipfile,hashlib,datetime,re
p=pathlib.Path(__file__).resolve().parent
prev=p.parent/'checkpoint-v18-index578'/'H3-DOT-2039-RESTORE-INDEX-v18.json'
d=json.loads(prev.read_text())
d['schema']='h3-dot-2039-unified-restore-index-v19'
d['created_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
d['pinned_head']='9590402a978f9245b1ee9e8e67dd83342b4bcb39';d['checkpoint_tree_sha']='37a8c63b1d9ec247362f285f72517fe9b1030f50'
d['status']='Through checkpoint599. No unconditional FA/FB/F/H3. QR key13/14/15 exact original local proofs actual, bank10/12; medium03/09 pending. R5 all22 generic plus5 concrete helper actual; original pinned r207 initial literal radial product actual, physical radial split required after memory failure; exact source data remotely saved. Old JDirect stage1 fully accepted, stage2 checkedAdd137 strict PASS incl original j13, independent K120 timed out, no accepted root. Official1275 unchanged, Claude U2. Separate key14 actual restoration completed, fixed base reused. Full offline not performed.'
added=[]
for f in sorted(p.glob('delta-*.json'),key=lambda x:int(x.stem.split('-')[1])):
 for row in json.loads(f.read_text()):
  n=row['path'];ptr=row['pointer'];z=re.search(r'([^\s]+\.zip) SHA256 ([a-f0-9]{64}); Library ID ([^.;\s]+)',ptr);assert z,(n,ptr)
  fp=n+'/'+z[1];assert len([b for b in row['blobs'] if b['path']==fp])==1
  d['archives'].append({'name':z[1],'sha256':z[2],'library_file_id':z[3],'pointer':n+'/ARCHIVE.txt','git_archive_path':fp})
  d['pointers'][n+'/ARCHIVE.txt']=ptr;d['git_blobs'].extend(row['blobs']);added.append(int(n))
assert added==list(range(579,600))
d['large_library_archives_v19']=[{'name':'H3_Dot_QRKey13ActualUnconditionalLocalSplit2039.zip','sha256':'e6c426680fe181ee487fed6dcf20c93af89e316e2b10f870296a73583b11c9d0','library_file_id':'libfile_fde3_f-5528f2f32ccc8191ba39d61f12741c41_d793ecd50af08191a0a41d7e23b43661','git_slices':'592–594','verified':'remote exact SHA/CRC and separate byte-identical split reconstruction'}]
d['notes']+='\nV19 adds all 21 checkpoints 579–599 verified exact Git remote tree metadata and pointers, prior indexes retained. Key14 separate actual restore checkpoint583 confirms 50 restored objects exact new import path, type, std3 and K; not full offline. Stage002 timeout preserved at599 and not treated as accepted.'
out=p/'H3-DOT-2039-RESTORE-INDEX-v19.json';out.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
zfile=p/'H3_DOT2039_RestoreIndex_v19.zip'
with zipfile.ZipFile(zfile,'w',zipfile.ZIP_DEFLATED) as z:
 z.write(out,out.name);z.write(__file__,'extend_index_v19.py')
 for f in sorted(p.glob('delta-*.json')):z.write(f,f.name)
 z.writestr('SHA256SUMS',hashlib.sha256(out.read_bytes()).hexdigest()+'  '+out.name+'\n')
with zipfile.ZipFile(zfile) as z:assert z.testzip() is None
print(len(d['archives']),len(d['git_blobs']),zfile.stat().st_size,hashlib.sha256(zfile.read_bytes()).hexdigest())
