"""Audit deleted/local historical tree paths for only the four missing originals.
No remote fetch and no recompilation."""
from pathlib import Path
import re,subprocess,os,concurrent.futures,json
r=Path.cwd(); d=r/'h3-p38-recovery-0412/research-metadata'
e={**os.environ,'GIT_NO_LAZY_FETCH':'1','GIT_NO_REPLACE_OBJECTS':'1'}
def git(*a):return subprocess.run(['git','-C',str(d),*a],env=e,capture_output=True,text=True,timeout=12)
c=git('cat-file','--batch-all-objects','--batch-check=%(objecttype) %(objectname)')
assert c.returncode==0
commits=[l.split()[1] for l in c.stdout.splitlines() if l.startswith('commit ')]
need=re.compile(r'FiveCorePhysicalCommonGeneric|FiveCorePhysicalPairFinite|FiveCoreReserveProductIndependence|SharedSpineActualPairDimension')
latest=git('ls-tree','-r','55a760ae2f34b42b1949c29d2e28619c3e128570')
latestSet=set(latest.stdout.splitlines())
def run(c):
 u=git('ls-tree','-r',c)
 rows=[l for l in u.stdout.splitlines() if need.search(l) and l not in latestSet]
 return c,u.returncode,rows
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as w: out=list(w.map(run,commits))
archive={row for _,_,z in out for row in z}
print(json.dumps(dict(local_commits=len(commits),walked=sum(n==0 for _,n,_ in out),unreadable=sum(n!=0 for _,n,_ in out),distinct_old_paths=sorted(archive),current_hits=[z for z in latestSet if need.search(z)]),ensure_ascii=False,indent=2))
