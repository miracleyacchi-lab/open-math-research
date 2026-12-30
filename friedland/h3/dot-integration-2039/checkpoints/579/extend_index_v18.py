import pathlib,json,glob,re,zipfile,hashlib,datetime
p=pathlib.Path(__file__).resolve().parent
prev=p.parent/'checkpoint-v17-index549'/'H3-DOT-2039-RESTORE-INDEX-v17.json'
d=json.loads(prev.read_text())
d['schema']='h3-dot-2039-unified-restore-index-v18'
d['created_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
d['pinned_head']='74489755d2dac7bd74298a721deb04378cb9b9c2'
d['checkpoint_tree_sha']='219dad3a9bee01bc393f665f07deb85403cd07da'
d['status']='Through checkpoint578. FA/FB/F/H3 NOT closed. QR key14 unconditional original local witness accepted, bank8/12; key15 original physical/entry/A/B accepted, inverse pending at checkpoint578. R5 all22 generic original Part/Repeat consumers accepted; r207 original pinned transcript recovered and product replay verified, all128 literal source products generated but no literal Lean acceptance. Old r93/94/96 raw exact types and DP-A11 exact match, selected graft pending. U2 assigned Claude, official1275 unchanged. Full offline restore not performed.'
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
assert added==list(range(550,579))
d['notes'] += '\nV18 adds all 29 checkpoints 550–578, exact remote Git tree and pointer metadata. No source-only candidate is counted as actual. Previous index and older recovery bases retained. Complete offline restore not executed; selected separate-dir actual import/type/standard3/K restore validated in checkpoint522.'
d['large_library_archives_v18']=[{'name':'H3_Dot_QR14And15ActualOuterAndPhysicalBases2039.zip','sha256':'ff041e51c1dda8f47eea703a1ea8fc75ccc5ba19a66712de7a29d82882e46982','library_file_id':'libfile_fde3_f-d8e7933a530c81918f2c642c3af2654b_d793ecd50af08191a0a41d7e23b43661','git_slices':'556–560','verified':'exact split restore SHA/CRC from Library'}, {'name':'H3_Dot_FA_R5PinnedR207TranscriptRecoveryV4_2039.zip','sha256':'2c8112507543e0ddb7c7d8462f7898d9d9b3aace15e33c9d3739c251f82fb429','library_file_id':'libfile_fde3_f-148c0da6b6e881918f70fb21df985466_d793ecd50af08191a0a41d7e23b43661','git_slices':'574–575','verified':'exact split restore; raw proof transcript not Lean'}, {'name':'H3_Dot_FA_R5R207GeneratedExactSourceData_2039.zip','sha256':'ca712a301d7d72485ed79b90aceec0879d9ee60f3cc42abfa31f92ab3cfe79e0','library_file_id':'libfile_fde3_f-52e9f0505e708191b368cf3b9a337387_d793ecd50af08191a0a41d7e23b43661','git_index':'577','verified':'actual materialized remote SHA and 342 member hash/CRC; source-only'}]
out=p/'H3-DOT-2039-RESTORE-INDEX-v18.json';out.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
zfile=p/'H3_DOT2039_RestoreIndex_v18.zip'
with zipfile.ZipFile(zfile,'w',zipfile.ZIP_DEFLATED) as z:
 z.write(out,out.name);z.write(__file__,'extend_index_v18.py')
 for f in sorted(p.glob('delta-*.json')):z.write(f,f.name)
 z.writestr('SHA256SUMS',hashlib.sha256(out.read_bytes()).hexdigest()+'  '+out.name+'\n')
with zipfile.ZipFile(zfile) as z:assert z.testzip() is None
print(len(d['archives']),len(d['git_blobs']),zfile.stat().st_size,hashlib.sha256(zfile.read_bytes()).hexdigest())
