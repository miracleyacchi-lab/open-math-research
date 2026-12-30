import pathlib,json,zipfile,hashlib,datetime,re
p=pathlib.Path(__file__).resolve().parent
prev=p.parent/'checkpoint-v19-index599'/'H3-DOT-2039-RESTORE-INDEX-v19.json'
d=json.loads(prev.read_text())
d['schema']='h3-dot-2039-unified-restore-index-v20'
d['created_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
d['pinned_head']='5650f48dbc354791498a53f23e45dbf1c78b03f0';d['checkpoint_tree_sha']='3186a5466c1fd909b015b9c7ad38b18e0e219fe2'
d['status']='Through checkpoint633. No unconditional FA/FB/F/H3. All twelve QR original local proofs actual, common25 orbit/paid/guarded record actual. R5 generic symbolic backward and pure radial data actual, pure radial row gates pending. JDirect stage2 independent K240 pass, original r93 paid record actual; stage3 later actual but not yet included in this pinned index. Official1275 unchanged, Claude U2. Full offline not performed.'
added=[]
for f in sorted(p.glob('delta-*.json'),key=lambda x:int(x.stem.split('-')[1])):
 for row in json.loads(f.read_text()):
  n=row['path'];ptr=row['pointer'];z=re.search(r'([^\s]+\.zip) SHA256 ([a-f0-9]{64}); Library ID ([^.;\s]+)',ptr);assert z,(n,ptr)
  fp=n+'/'+z[1];assert len([b for b in row['blobs'] if b['path']==fp])==1
  d['archives'].append({'name':z[1],'sha256':z[2],'library_file_id':z[3],'pointer':n+'/ARCHIVE.txt','git_archive_path':fp})
  d['pointers'][n+'/ARCHIVE.txt']=ptr;d['git_blobs'].extend(row['blobs']);added.append(int(re.match(r"\d+",n)[0]))
assert added==list(range(600,634))
d['large_library_archives_v20']=[{'name':'H3_Dot_FA_R5R207SymbolicBackwardAndPureDataActual_2039.zip','sha256':'859bf41ccd4ccebc212e3a1e544180e90f6000bc40d3efc5e4de8800c4764f88','library_file_id':'libfile_fde3_f-01e6eee8b37c8191a88b8b478986bed4_d793ecd50af08191a0a41d7e23b43661','git_slices':'632–633','verified':'remote exact SHA/CRC and separate byte-identical split reconstruction'}, {'name':'H3_Dot_QRCommon25ActualPostDPFARecord2039.zip','sha256':'38fdae97b49fd2717e09075a96ae3abd1179eef2c09d1d3e75988d75247aa2f4','library_file_id':'libfile_fde3_f-4a76d5a411548191affd7d0c5b9e0cb0_d793ecd50af08191a0a41d7e23b43661','git_archive':'631','verified':'remote hash and 45 member hashes exact'}]
d['notes']+='\nV20 adds 34 checkpoints 600–633 verified exact Git tree metadata and pointers, prior indexes retained. Common25 exact paid record and R5 symbolic backward/pure data verified, no whole FA. Stage2 K240 accepted without repeating strict. Full offline not performed.'
out=p/'H3-DOT-2039-RESTORE-INDEX-v20.json';out.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
zfile=p/'H3_DOT2039_RestoreIndex_v20.zip'
with zipfile.ZipFile(zfile,'w',zipfile.ZIP_DEFLATED) as z:
 z.write(out,out.name);z.write(__file__,'extend_index_v20.py')
 for f in sorted(p.glob('delta-*.json')):z.write(f,f.name)
 z.writestr('SHA256SUMS',hashlib.sha256(out.read_bytes()).hexdigest()+'  '+out.name+'\n')
with zipfile.ZipFile(zfile) as z:assert z.testzip() is None
print(len(d['archives']),len(d['git_blobs']),zfile.stat().st_size,hashlib.sha256(zfile.read_bytes()).hexdigest())
