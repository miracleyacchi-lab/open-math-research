import subprocess,resource,time,pathlib,os,sys
p=pathlib.Path('.')
assert os.environ.get('ROOT65')
base=['lean', '--load-dynlib='+os.environ['ROOT65']+'/runtime/n.so','-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false','-Dexponentiation.threshold=32000000','-DmaxHeartbeats=6000000']
startall=time.time();total=float(os.environ.get('FB_SMALL_LIMIT','50'))
for m,mode in [tuple(x.split(':')) for x in sys.argv[1:]]:
 if time.time()-startall>total-7: print('SKIP budget',m,flush=True);break
 missing=[line.strip().split()[1] for line in (p/(m+'.lean')).read_text().splitlines() if line.startswith('import ') and (p/(line.strip().split()[1]+'.lean')).exists() and not (p/(line.strip().split()[1]+'.olean')).exists()]
 if missing: print('SKIP missing local checked module',m,missing,flush=True);continue
 if mode=='new':todo=[('strict',base+['-o',m+'.olean',m+'.lean'])]
 else:todo=[]
 todo += [('type',base+[m+'Type.lean']),('kernel',['leanchecker','-v',m])]
 successful=True
 for k,cmd in todo:
  if not successful:break
  log=p/(m+'.'+k+'.log');st=p/(m+'.'+k+'.stats')
  assert not log.exists() and not st.exists(),(m,k,'immutable prior log exists')
  t=time.time()
  try:
   v=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=max(4,min(21,total-(time.time()-startall))))
   b=v.stdout;rc=v.returncode
  except subprocess.TimeoutExpired as v:b=v.stdout or b'';b+=b'\nTIMEOUT\n';rc=124
  log.write_bytes(b);st.write_text(f'elapsed={time.time()-t:.3f} peak_child_KiB={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss} return={rc}\n'+repr(cmd)+'\n')
  print(m,k,st.read_text().splitlines()[0],flush=True)
  if rc!=0 or b'warning:' in b or b'sorryAx' in b or b'error:' in b:
   successful=False;print(b[-2600:].decode(errors='replace'),flush=True)
   print('STOP ON FIRST FAILURE',m,k,flush=True);sys.exit(1)
  if time.time()-startall>total-3:break
print('TOTAL',round(time.time()-startall,3))
