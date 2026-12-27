from pathlib import Path as P
import hashlib,json,sys,tarfile,shutil,fcntl,resource,re,os,time,subprocess as S
n=P(__file__).resolve().parent;h=n.parent;r=h.parent;b=r/'restored-h3-1227';remote=h/'remote-readback';plan=json.loads((n/'pinned-replay-plan.json').read_text());H=lambda x:hashlib.sha256(x).hexdigest();spec=json.loads(P(sys.argv[1]).read_text());units=spec['original_archives'];mods=[v['mod']for v in plan['records']];assert list(units)==mods and len(units)==14
work=n/'cold-from-fourteen-individually-remote-pinned-original-FA122-stage-returns';assert not work.exists(),'do not repeat a partial / same cold path';assert isinstance(spec['original_archives'],dict);assert plan['rows']==4500
for i,mod in enumerate(mods):
 v=units[mod];file=remote/v['archive'];assert re.fullmatch('[A-Za-z0-9-]+.tar.xz',file.name) and H(file.read_bytes())==v['sha256'];assert v['library_file_id'].startswith('libfile_') and v['file_id'].startswith('file_') and v['git_locator'];acc=json.loads((n/'logs'/(mod+'.accepted')).read_bytes());assert H((n/'objects'/(mod+'.olean')).read_bytes())==acc['raw'] and acc['src']==plan['records'][i]['src'] and all(c['exit']==0 for c in acc['checks'].values())
# If a full separate copy of every raw would endanger the 800MiB floor, do not silently fake offline restoration.
rawsize=sum((n/'objects'/(m+'.olean')).stat().st_size for m in mods);assert shutil.disk_usage(n).free>rawsize+820*(1024**2),'no independent cold allocation; report and keep originals'
work.mkdir();olist=work/'objects';slist=work/'source';logs=work/'logs';[x.mkdir() for x in (olist,slist,logs)];meta={}
for i,mod in enumerate(mods):
 v=units[mod];f=remote/v['archive'];acc=json.loads((n/'logs'/(mod+'.accepted')).read_bytes());must=set();seen=set();got={}
 with tarfile.open(f,mode='r|xz')as arc:
  for tm in arc:
   name=tm.name;assert tm.isfile() and not P(name).is_absolute() and '..'not in P(name).parts and name not in seen;seen.add(name);src=arc.extractfile(tm)
   if name=='SHA256SUMS':
    assert len(seen)==1;must={key:value for value,key in(line.split('  ',1)for line in src.read().decode().splitlines())};continue
   assert name in must
   target=(olist/(mod+'.olean')) if name=='objects/'+mod+'.olean' and mod!='FASolved15' else (slist/(mod+'.lean') if name=='source/'+mod+'.lean' else None)
   hh=hashlib.sha256();out=target.open('xb')if target else None
   try:
    while bb:=src.read(524288):
     hh.update(bb)
     if out:out.write(bb)
   finally:
    if out:out.close()
   assert hh.hexdigest()==must[name]
   if name in ('objects/'+mod+'.olean','source/'+mod+'.lean'):got[name[:name.find('/')]]=hh.hexdigest()
 assert seen==set(must)|{'SHA256SUMS'} and got=={'objects':acc['raw'],'source':acc['src']};meta[mod]={'src':acc['src'],'raw':acc['raw'],'archive':v,'members':len(seen)}
fast=h/'replay38/cold-all-8096-from-ten-actual-remote-deltas/objects';assert H((fast/'Fast267.olean').read_bytes())==plan['do_not_recompute_Fast267'];parents=[str(olist),str(fast),str(h/'fa22-verified-raw/selected/finish'),str(h/'fa22-verified-raw/selected/handnew/burst'),str(h/'fa22-verified-raw/selected/research'),*(r/'h3-recovery-1227/recovered-root-physical.path').read_text().strip().split(':'),str(b/'parent-193-extra'),str(b/'old199-original')];assert str(n/'objects')not in parents
m='FASolved15';s=slist/(m+'.lean');au=slist/'AuditTheEntireGenuineNativeFA122GridFromReturnedFourteenPhysicalSourcesDec27.lean';au.write_text('import FASolved15\nopen RectangularH3\nexample : GridSpan 15 15 33 122 := H3FALinear.solved122\n#check @H3FALinear.solved122\n#print axioms H3FALinear.solved122\n');env=dict(os.environ,PATH=str(b/'toolchain/lean-4.33.1-linux/bin')+':'+os.environ['PATH'],LEAN_PATH=':'.join(dict.fromkeys(parents)));o=olist/(m+'.olean');checks={};(work/'physical.path').write_text(env['LEAN_PATH']+'\n')
with(b/'lean.lock').open('ab')as lk:
 fcntl.flock(lk,fcntl.LOCK_EX);assert int(re.search(r'MemAvailable:\s*(\d+)',P('/proc/meminfo').read_text())[1])>=7500000;resource.setrlimit(resource.RLIMIT_FSIZE,(16*1024**2,16*1024**2));le=['lean','-j1','-M5700','-DwarningAsError=true','-Ddebug.skipKernelTC=false']
 for tag,cmd in [('strict',le+['-o',str(o),str(s)]),('type-standard3',le+[str(au)]),('independentK',['leanchecker','-v',m])]:
  tm=time.monotonic();fn=logs/(tag+'.log')
  with fn.open('xb')as out:p=S.run(['timeout','180',*cmd],env=env,cwd=slist,stdout=out,stderr=S.STDOUT)
  data=fn.read_bytes();checks[tag]={'exit':p.returncode,'seconds':round(time.monotonic()-tm,3),'log':H(data)};assert p.returncode==0 and H(o.read_bytes())==meta[m]['raw'] and not any(a in data for a in [b'error:',b'PANIC',b'sorryAx',b'uncaught exception'])
  if tag!='independentK':assert b'H3FALinear.solved122' in data and {x.strip()for v in re.findall(r'depends on axioms:\s*\[([^\]]+)\]',data.decode())for x in v.split(',')}=={'propext','Classical.choice','Quot.sound'}
  else:assert ('replaying '+m).encode()in data
(work/'accepted.json').write_text(json.dumps({'source':meta[m]['src'],'raw':meta[m]['raw'],'real_all_4500_path':meta,'exact_final':'RectangularH3.GridSpan 15 15 33 122','checks':checks,'full_offline':False,'prior_Fast267_and_its_remote_cold_originals_reused_not_recomputed':True,'physical_raw_independently_streamed':True},indent=2)+'\n')
