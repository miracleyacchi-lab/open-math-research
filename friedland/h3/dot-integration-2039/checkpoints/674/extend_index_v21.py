import pathlib,json,zipfile,hashlib,datetime,re
p=pathlib.Path(__file__).resolve().parent
prev=p.parent/'checkpoint-v20-index633'/'H3-DOT-2039-RESTORE-INDEX-v20.json'
d=json.loads(prev.read_text())
d['schema']='h3-dot-2039-unified-restore-index-v21'
d['created_at']=datetime.datetime.now(datetime.timezone.utc).isoformat()
d['pinned_head']='cfa22c1e39da7540f5922e75397e50a95d5ac0ca';d['checkpoint_tree_sha']='f322f712570f82a83fac3914d15e652f44d7be0a'
d['status']='Through checkpoint673. Official1275 unchanged; no unconditional FA/FB/F/H3. FA W13x21 71/73, W13x22 55/76 exact guarded necessary labels. Original r96 exact paid. R207 all pure radial rows, physical common chart, owner000 first two products and generic physical arm read actual; no Part. R192 single fixed original seed data + 596 independent supplied products actual numeric audit, not Lean. FB singleton projection, free kernel, physical augmented and reindex actual. Full offline not performed.'
added=[]
for f in sorted(p.glob('delta-*.json'),key=lambda x:int(x.stem.split('-')[1])):
 for row in json.loads(f.read_text()):
  n=row['path'];ptr=row['pointer'];z=re.search(r'([^\s]+\.zip) SHA256 ([a-f0-9]{64}); Library ID ([^.;\s]+)',ptr);assert z,(n,ptr)
  fp=n+'/'+z[1];assert len([b for b in row['blobs'] if b['path']==fp])==1
  d['archives'].append({'name':z[1],'sha256':z[2],'library_file_id':z[3],'pointer':n+'/ARCHIVE.txt','git_archive_path':fp})
  d['pointers'][n+'/ARCHIVE.txt']=ptr;d['git_blobs'].extend(row['blobs']);added.append(int(re.match(r"\d+",n)[0]))
assert added==list(range(634,674))
d['large_library_archives_v21']=[
{'name':'H3_Dot_FAJDirectLowStage003R96ActualAccepted2039.zip','sha256':'63540eac66cc0509a4087c995cd81e90e21f2b6242def5fdb2d37874bb0383d0','library_file_id':'libfile_fde3_f-8469464d3bd48191be7d291968f95340_d793ecd50af08191a0a41d7e23b43661','git_slices':'636–637','verified':'exact whole and slice reconstruction SHA/CRC'},
{'name':'H3_Dot_FA_R192FixedSeedCompressedCertificateActualData2039.zip','sha256':'c23d21ed0321afc981a4f2d58907c2eb2b4c1695207aaf4c712ef19cdd5a0ebb','library_file_id':'libfile_fde3_f-4fb8f15321108191b3d6468dbdf22199_d793ecd50af08191a0a41d7e23b43661','git_slices':'663–666','verified':'original fixed seed data only, later independent numeric products; no Lean closure'}]
d['notes']+='\nV21 adds 40 checkpoints 634–673 verified exact Git tree metadata and pointers, prior indexes retained. Actual FA bands W13x21 71/73 and W13x22 55/76, r96 original guarded paid; actual FB singleton augmentation, original R207 radial common chart and first owner products, R192 fixed source data independent products only. Full offline not performed.'
out=p/'H3-DOT-2039-RESTORE-INDEX-v21.json';out.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n')
zfile=p/'H3_DOT2039_RestoreIndex_v21.zip'
with zipfile.ZipFile(zfile,'w',zipfile.ZIP_DEFLATED) as z:
 z.write(out,out.name);z.write(__file__,'extend_index_v21.py')
 for f in sorted(p.glob('delta-*.json')):z.write(f,f.name)
 z.writestr('SHA256SUMS',hashlib.sha256(out.read_bytes()).hexdigest()+'  '+out.name+'\n')
with zipfile.ZipFile(zfile) as z:assert z.testzip() is None
print(len(d['archives']),len(d['git_blobs']),zfile.stat().st_size,hashlib.sha256(zfile.read_bytes()).hexdigest())
