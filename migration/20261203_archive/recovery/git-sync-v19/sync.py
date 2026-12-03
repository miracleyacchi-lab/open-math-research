#!/usr/bin/env python3
"""Append-only research sync via Git transport. No REST, force, checkout or token input."""
import argparse, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path, PurePosixPath

BRANCH = 'research/erdos1052-shared-ledger'
REF = 'refs/heads/' + BRANCH
LEDGER = 'diagnostics/ERDOS1052_SHARED_LEDGER.md'
INDEX = 'diagnostics/erdos1052-research/README.md'
ROOT = 'diagnostics/erdos1052-research/'

class SyncError(Exception): pass

def sha(b): return hashlib.sha256(b).hexdigest()

def git(repo, args, *, data=None, env=None, check=True):
    p=subprocess.run(['git','-C',str(repo),*args],input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env)
    if check and p.returncode:
        raise SyncError('Git command failed: '+ ' '.join(args[:3])+'\n'+p.stderr.decode('utf-8','replace').strip())
    return p

def out(repo,args,**kw): return git(repo,args,**kw).stdout.strip().decode('utf-8')

def validate_path(p):
    q=PurePosixPath(p)
    if not p.startswith(ROOT) or p==INDEX or q.is_absolute() or '..' in q.parts or '\\' in p or '\x00' in p or '\n' in p or ',' in p or str(q)!=p:
        raise SyncError('Invalid payload path: '+p)

def read_blob(repo,head,path):
    # Read tree by exact path; do not misclassify a failed read as absent.
    entry=git(repo,['ls-tree','-z',head,'--',path]).stdout
    if not entry:return None
    entries=entry.rstrip(b'\0').split(b'\0')
    if len(entries)!=1:raise SyncError('Unexpected tree entry: '+path)
    meta,name=entries[0].split(b'\t',1)
    mode,typ,oid=meta.split()
    if name.decode('utf-8')!=path or typ!=b'blob' or mode not in (b'100644',b'100755'):
        raise SyncError('Not a regular file: '+path)
    return git(repo,['cat-file','blob',oid.decode('ascii')]).stdout

def load_bundle(bundle):
    m=json.loads((bundle/'manifest.json').read_text(encoding='utf-8'))
    if m.get('branch')!=BRANCH:raise SyncError('Wrong target branch')
    payload={}
    for x in m['files']:
        p=x['path'];validate_path(p)
        if p in payload:raise SyncError('Duplicate payload path')
        f=(bundle/'payload'/Path(p)).resolve()
        if not f.is_relative_to((bundle/'payload').resolve()):raise SyncError('Path escapes payload')
        b=f.read_bytes()
        if sha(b)!=x['sha256']:raise SyncError('Hash mismatch: '+p)
        payload[p]=b
    blocks=m['append']
    for path,entries in blocks.items():
        if path not in (LEDGER,INDEX):raise SyncError('Wrong append target')
        for ent in entries:
            mark=ent['marker'];txt=ent['text']
            if not re.fullmatch(r'<!-- [A-Za-z0-9_-]+ -->',mark) or txt.count(mark)!=1 or sha(txt.encode())!=ent['sha256']:
                raise SyncError('Invalid append block')
    return payload,blocks

def plan(repo,head,payload,blocks):
    changes={};existing=[];markers=[]
    for p,b in payload.items():
        old=read_blob(repo,head,p)
        if old is None:changes[p]=b
        elif old==b:existing.append(p)
        else:raise SyncError('Existing file differs; refusing overwrite: '+p)
    for p,entries in blocks.items():
        old=read_blob(repo,head,p)
        if old is None:raise SyncError('Required ledger/index missing: '+p)
        txt=old.decode('utf-8');new=txt
        for ent in entries:
            marker=ent['marker'];count=new.count(marker)
            if count>1:raise SyncError('Duplicate marker: '+marker)
            if count==1:markers.append(marker);continue
            new+=('' if new.endswith('\n\n') else '\n' if new.endswith('\n') else '\n\n')+ent['text'].strip('\n')+'\n'
        if new!=txt:
            assert new.startswith(txt)
            changes[p]=new.encode('utf-8')
    return changes,existing,markers

def fetch(repo,remote):
    git(repo,['fetch','--no-tags',remote,REF]);return out(repo,['rev-parse','FETCH_HEAD^{commit}'])

def build_commit(repo,head,changes):
    with tempfile.TemporaryDirectory(prefix='e1052-index-') as td:
        env=dict(os.environ,GIT_INDEX_FILE=str(Path(td)/'index'))
        git(repo,['read-tree',head],env=env)
        for p,b in changes.items():
            oid=out(repo,['hash-object','-w','--stdin'],data=b)
            git(repo,['update-index','--add','--cacheinfo','100644,'+oid+','+p],env=env)
        tree=out(repo,['write-tree'],env=env)
    return out(repo,['commit-tree',tree,'-p',head,'-m','research: recover pending Erdős 1052 records and leaf-path bounds'])

def sync(repo,remote,payload,blocks,apply=False):
    for attempt in range(2):
        head=fetch(repo,remote)
        changes,existing,markers=plan(repo,head,payload,blocks)
        print(json.dumps({'head':head,'attempt':attempt+1,'changed_paths':list(changes),'already_matching':len(existing),'already_present_markers':len(markers)},ensure_ascii=False))
        if not changes:return {'status':'VERIFIED_ALREADY_SYNCED','head':head}
        if not apply:return {'status':'DRY_RUN_NO_PUSH','head':head,'changes':len(changes)}
        commit=build_commit(repo,head,changes)
        # No force; a concurrent advancement cannot be overwritten.
        p=git(repo,['push',remote,commit+':'+REF],check=False)
        try: newest=fetch(repo,remote)
        except SyncError as e:raise SyncError('Push outcome not verified; keep bundle and retry later.\n'+str(e))
        remain,_,_=plan(repo,newest,payload,blocks)
        if not remain:return {'status':'SYNC_VERIFIED','head':newest,'created_commit':commit}
        if p.returncode==0:
            raise SyncError('Push returned success but readback incomplete; keep bundle')
        if newest==head:
            raise SyncError('Push failed without branch advancement; no retry: '+p.stderr.decode('utf-8','replace'))
        if attempt==0:print('Branch advanced concurrently; reapply append-only plan on fresh head.')
    raise SyncError('Concurrent changes prevented sync; nothing force-pushed. Retry later.')

def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('--repo',type=Path,default=Path.cwd());a.add_argument('--remote',default='origin');a.add_argument('--apply',action='store_true');a.add_argument('--bundle',type=Path,default=Path(__file__).resolve().parent);args=a.parse_args()
    try:
        remote=out(args.repo,['remote','get-url',args.remote]);normalized=remote.lower().rstrip('/').removesuffix('.git')
        if normalized not in ('https://github.com/miracleyacchi-lab/open-math-agents','git@github.com:miracleyacchi-lab/open-math-agents','ssh://git@github.com/miracleyacchi-lab/open-math-agents'):
            raise SyncError('Expected the specified GitHub fork; check remote URL (no credentials are requested).')
        payload,blocks=load_bundle(args.bundle);print(json.dumps(sync(args.repo,args.remote,payload,blocks,args.apply)))
    except (SyncError,OSError,ValueError,KeyError) as e:
        print('SYNC_NOT_CONFIRMED: '+str(e));raise SystemExit(1)
if __name__=='__main__':main()
