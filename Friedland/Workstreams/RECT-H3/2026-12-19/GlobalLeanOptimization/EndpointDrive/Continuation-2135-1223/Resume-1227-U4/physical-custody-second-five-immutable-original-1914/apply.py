import csv,fcntl,hashlib,json,os,stat,subprocess,time
from pathlib import Path
R=Path('/workspace/scratch/2ad3bf610b58'); B=R/'restored-h3-1227'; D=R/'u4-1227/immutable-verified-physical-dedupe-second-1912'
sha=lambda p:hashlib.file_digest(open(p,'rb'),'sha256').hexdigest()
rec=json.load(open(D/'PRE-REPLACE-ACTUAL-FILE-RECEIPT.json'))
def meta(p):
 s=p.stat()
 return {'path':str(p.relative_to(R)),'device':s.st_dev,'inode':s.st_ino,'nlink':s.st_nlink,'size':s.st_size,'blocks512':s.st_blocks,'atime_ns':s.st_atime_ns,'mtime_ns':s.st_mtime_ns,'ctime_ns':s.st_ctime_ns,'mode':s.st_mode,'uid':s.st_uid,'gid':s.st_gid,'sha256':sha(p),'xattrs':{n:os.getxattr(p,n).hex() for n in sorted(os.listxattr(p))}}
def space():
 s=os.statvfs(R);return {'free_bytes':s.f_bavail*s.f_frsize,'all_free_bytes':s.f_bfree*s.f_frsize}
with open(B/'lean.lock','a+') as lock:
 try:fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 except BlockingIOError:print('SKIP shared lock held; no change');raise SystemExit(75)
 before=space()
 result={'before':before,'actual_start_ns':time.time_ns(),'pre_ledger_sha256':sha(D/'PRE-REPLACE-ACTUAL-FILE-RECEIPT.json'),'changed':[],'skipped':[]}
 for it in rec['items']:
  k,p=(R/it[x]['path'] for x in ('keep','target'))
  try:
   assert k.is_file() and p.is_file() and not k.is_symlink() and not p.is_symlink()
   for role,q in [('keep',k),('target',p)]:
    v=meta(q)
    # atime legitimately changes by read-only hash reads; all other original attributes must hold
    for f in ['device','inode','nlink','size','mtime_ns','ctime_ns','mode','uid','gid','sha256','xattrs']:
     assert v[f]==it[role][f],(q,f,v[f],it[role][f])
   # Shared exact Lean lock is held for the whole operation. Check files
   # have no open FD/mmap/lease; require exclusive write leases as an
   # additional kernel-level non-use check. No file byte write performed.
   check=subprocess.run(['lsof','-t','--',str(k),str(p)],capture_output=True,text=True,timeout=15)
   assert check.returncode==1 and not check.stdout.strip() and not check.stderr.strip(), ('lsof',check.returncode,check.stdout,check.stderr)
   fds=[]
   try:
    for q in [k,p]:
     fd=os.open(q,os.O_RDWR|os.O_CLOEXEC|os.O_NOFOLLOW);fds.append(fd)
     fcntl.fcntl(fd,fcntl.F_SETLEASE,fcntl.F_WRLCK)
     assert fcntl.fcntl(fd,fcntl.F_GETLEASE)==fcntl.F_WRLCK
   finally:
    for fd in fds:
     try: fcntl.fcntl(fd,fcntl.F_SETLEASE,fcntl.F_UNLCK)
     finally: os.close(fd)
   tmp=p.parent/('.temporary-verified-same-inode-'+p.name)
   assert not tmp.exists()
   os.link(k,tmp,follow_symlinks=False)
   try:
    assert meta(tmp)['sha256']==it['keep']['sha256'];assert p.stat().st_ino==it['target']['inode']
    os.replace(tmp,p)
   finally:
    if tmp.exists():tmp.unlink()
   after_k,after_p=meta(k),meta(p)
   assert after_k['inode']==after_p['inode']==it['keep']['inode']
   for f in ['size','mode','uid','gid','sha256','xattrs']:
    assert after_k[f]==after_p[f]==it['target'][f]
   result['changed'].append({'file':it['name'],'old_target_inode':it['target']['inode'],'new_keep':after_k,'new_target':after_p,'old_target_bytes_preserved_sha':it['target']['sha256'],'no_lsof_users':True,'write_lease_nonuse_check':True,'accounted_old_secondary_allocated_bytes':it['target']['blocks512']*512})
   print('verified preserved both paths',it['name'],after_k['inode'],flush=True)
  except Exception as e:
   result['skipped'].append({'file':it['name'],'reason':repr(e)})
   print('SKIP',it['name'],repr(e),flush=True)
  now=space();result['after_current']=now
  with (D/'ACTUAL-REPLACE-RECEIPT-WRITING.json').open('w') as f:json.dump(result,f,indent=2);f.write('\n')
 result['actual_end_ns']=time.time_ns();result['after']=space()
 with (D/'ACTUAL-REPLACE-RECEIPT.json').open('x') as f:json.dump(result,f,indent=2);f.write('\n')
 print('DONE:',len(result['changed']), 'skipped',len(result['skipped']), 'free delta',result['after']['free_bytes']-before['free_bytes'])
