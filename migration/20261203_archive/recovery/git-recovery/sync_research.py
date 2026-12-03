#!/usr/bin/env python3
"""Publish the packaged research records using the user's existing gh login.
No token is requested or printed. No force, no deletion, no main-branch update.
Run without --apply for a local integrity check and an authenticated read-only plan.
"""
import argparse, base64, hashlib, json, subprocess, time
from pathlib import Path, PurePosixPath

ROOT=Path(__file__).resolve().parent
REPO='miracleyacchi-lab/open-math-agents'
BRANCH='research/erdos1052-shared-ledger'
PREFIX='diagnostics/erdos1052-research/'
LEDGER='diagnostics/ERDOS1052_SHARED_LEDGER.md'
INDEX=PREFIX+'README.md'
MARK='<!-- erdos1052-archive-recovery-20261201 -->'

def api(path, payload=None, method='GET'):
    cmd=['gh','api','--method',method,path]
    if payload is not None:
        cmd+=['--input','-']
        data=json.dumps(payload,ensure_ascii=False).encode('utf-8')
    else: data=None
    p=subprocess.run(cmd,input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if p.returncode:
        raise RuntimeError(f'GitHub {method} failed for {path}: '+p.stderr.decode('utf-8','replace'))
    return json.loads(p.stdout)

def endpoint(s):return 'repos/'+REPO+'/'+s

def head():return api(endpoint('git/ref/heads/'+BRANCH))['object']['sha']

def blob_id(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def get_tree(sha,recursive=False):
    r=api(endpoint('git/trees/'+sha+('?recursive=1' if recursive else '')))
    if r.get('truncated'):raise RuntimeError('Tree listing truncated; stopped without changing ref')
    return {i['path']:i for i in r['tree']}

def read_blob(sha):
    r=api(endpoint('git/blobs/'+sha))
    data=base64.b64decode(r['content'])
    if blob_id(data)!=sha:raise RuntimeError('Blob hash mismatch')
    return data

def current_files(commit):
    tree_sha=api(endpoint('git/commits/'+commit))['tree']['sha']
    rt=get_tree(tree_sha); diag=get_tree(rt['diagnostics']['sha'])
    items={LEDGER:diag['ERDOS1052_SHARED_LEDGER.md']}
    if 'erdos1052-research' in diag:
        items.update({PREFIX+k:v for k,v in get_tree(diag['erdos1052-research']['sha'],True).items()})
    return tree_sha,items

def append_once(original, text, marker):
    if marker.encode() in original:return original
    return original+b'\n\n'+text.encode('utf-8')+b'\n'

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--apply',action='store_true',help='write one new fast-forward commit to the research branch')
    parser.add_argument('--local-only',action='store_true',help='only check files, without gh or network')
    args=parser.parse_args()
    manifest=json.loads((ROOT/'manifest.json').read_text(encoding='utf-8'))
    local={}
    for path,record in manifest['files'].items():
        pp=PurePosixPath(path)
        if not path.startswith(PREFIX) or pp.is_absolute() or '..' in pp.parts:
            raise RuntimeError('Invalid package path: '+path)
        data=(ROOT/'payload'/Path(*pp.parts)).read_bytes()
        if hashlib.sha256(data).hexdigest()!=record['sha256'] or blob_id(data)!=record['git_blob']:
            raise RuntimeError('Integrity failure: '+path)
        local[path]=data
    print('LOCAL_ARCHIVE_HASHES_ACCEPTED',len(local),'files',flush=True)
    if args.local_only:return
    old=head(); tree,existing=current_files(old)
    print('BASE_HEAD',old,flush=True)
    changes={}
    for path,data in local.items():
        prior=existing.get(path)
        if prior:
            if prior['type']!='blob' or prior['sha']!=blob_id(data):
                raise RuntimeError('Existing different file: '+path+'; no overwriting. Review the conflict.')
        else:changes[path]=data
    if INDEX not in existing:raise RuntimeError('Central README missing; stop and check branch')
    index=read_blob(existing[INDEX]['sha'])
    ledger=read_blob(existing[LEDGER]['sha'])
    newidx=append_once(index,(ROOT/'INDEX_APPEND.md').read_text(encoding='utf-8'),MARK)
    newled=append_once(ledger,(ROOT/'LEDGER_APPEND.md').read_text(encoding='utf-8'),MARK)
    if newidx!=index:changes[INDEX]=newidx
    if newled!=ledger:changes[LEDGER]=newled
    print('PLAN',len(changes),'additions/append-only index and ledger updates',flush=True)
    if not changes:
        print('ALREADY_SYNCED',old,flush=True);return
    if not args.apply:
        print('READ_ONLY_PLAN_OK; rerun with --apply to publish',flush=True);return
    entries=[]
    for path,data in sorted(changes.items()):
        # Use inline UTF-8 content for small text files; preserve exact original binary ZIP bytes.
        if path.endswith('.zip') or len(data)>200000:
            sha=api(endpoint('git/blobs'),{'content':base64.b64encode(data).decode(),'encoding':'base64'},'POST')['sha']
            if sha!=blob_id(data):raise RuntimeError('Uploaded blob hash mismatch: '+path)
            entries.append({'path':path,'mode':'100644','type':'blob','sha':sha})
            print('BLOB_OK',path,sha,flush=True)
            time.sleep(1)
        else:
            entries.append({'path':path,'mode':'100644','type':'blob','content':data.decode('utf-8')})
    # Keep all paths not mentioned in entries by using the exact old tree.
    newtree=api(endpoint('git/trees'),{'base_tree':tree,'tree':entries},'POST')['sha']
    newcommit=api(endpoint('git/commits'),{'message':'research(erdos1052): archive recovery and source-count bound','tree':newtree,'parents':[old]},'POST')['sha']
    # Check the complete proposed tree, before touching the branch ref.
    _,proposed=current_files(newcommit)
    for path,data in {**local,**changes}.items():
        if proposed.get(path,{}).get('sha')!=blob_id(data):raise RuntimeError('Proposed commit mismatch: '+path)
    if head()!=old:raise RuntimeError('Branch advanced during preparation; retry to merge latest ledger. No ref update attempted.')
    api(endpoint('git/refs/heads/'+BRANCH),{'sha':newcommit,'force':False},'PATCH')
    # The branch can advance concurrently after a successful update; validate the visible files.
    h=head();_,visible=current_files(h)
    for path,data in local.items():
        if visible.get(path,{}).get('sha')!=blob_id(data):raise RuntimeError('Readback mismatch: '+path)
    for path in (INDEX,LEDGER):
        if MARK.encode() not in read_blob(visible[path]['sha']):raise RuntimeError('Missing synchronization marker: '+path)
    print('ERDOS1052_ARCHIVE_PUBLISHED_AND_VERIFIED',newcommit,'visible head',h,flush=True)

if __name__=='__main__':main()
