import csv,hashlib,json,os,stat
from pathlib import Path
R=Path('/workspace/scratch/2ad3bf610b58')
B=R/'restored-h3-1227'
D=R/'u4-1227/immutable-verified-physical-dedupe-1859'
ledger=B/'manifests/full-physical-supplement-selected.tsv'
sources=B/'manifests/physical-supplement-sources43.json'
sha=lambda p:hashlib.file_digest(open(p,'rb'),'sha256').hexdigest()
def meta(p):
 s=p.stat()
 return {'path':str(p.relative_to(R)), 'device':s.st_dev,'inode':s.st_ino,'nlink':s.st_nlink,'size':s.st_size,'blocks512':s.st_blocks,'atime_ns':s.st_atime_ns,'mtime_ns':s.st_mtime_ns,'ctime_ns':s.st_ctime_ns,'mode':s.st_mode,'uid':s.st_uid,'gid':s.st_gid,'sha256':sha(p),'xattrs':{n:os.getxattr(p,n).hex() for n in sorted(os.listxattr(p))}}
l={r['object']:r for r in csv.DictReader(ledger.open(),delimiter='\t')}
source={r['archive']:r for r in json.load(sources.open())}
out=[]
for n in ['UpperCanonical193','Data31','Data29','Data27','Data25']:
 m=n+'.olean'; keep=B/('parent-193-extra' if n.startswith('Upper') else 'chat194-199-original')/m; dup=B/'separate-physical-replay-1770'/m
 assert keep.is_file() and dup.is_file() and not keep.is_symlink() and not dup.is_symlink()
 orig=meta(keep); copy=meta(dup); dep=l[m]; arc=source[dep['archive']]
 assert orig['device']==copy['device'] and orig['inode']!=copy['inode'] and copy['nlink']==1
 for f in ['size','mode','uid','gid','sha256','xattrs']: assert orig[f]==copy[f], (n,f)
 assert orig['sha256']==dep['sha256'] and arc['sha256']==dep['archive_sha256']
 out.append({'name':m,'keep':orig,'target':copy,'original_member':dep,'original_archive':arc,'authority':'1770 prior remote replay SHA-verified; source receipt 43 archives; full2221 independent raw restoration kept separately'})
record={'scope':'Only 5 regenerable olean secondary physical copies, names and original mathematical bytes retained; no source/archive/unique object modified. Original previous mtime/ctime recorded. Hardlink will change only the secondary path previous mtime/ctime and link counts (ctime change inherent); mathematical bytes and all requested ownership/mode/xattrs remain identical.',
'plan_utc_ns':__import__('time').time_ns(),'original_ledger_sha256':sha(ledger),'archive_source_index_sha256':sha(sources),'estimated_bytes':sum(p['target']['blocks512']*512 for p in out),'items':out}
with (D/'PRE-REPLACE-ACTUAL-FILE-RECEIPT.json').open('x') as f:json.dump(record,f,indent=2);f.write('\n')
print('planned',len(out),'allocated bytes',record['estimated_bytes'])
