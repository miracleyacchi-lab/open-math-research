#!/usr/bin/env python3
"""Bounded archive-and-cleanup for explicitly identified legacy research refs.
Requires the existing non-shallow open-math-submit clone, git, gh and Python.
No checkout, Lean, WSL setup, force-push of commits, or PR closing.
Local-cache edition: no remote object fetch; missing/incomplete branches are skipped.
Default: read-only eligibility check. --apply: archive, show exact refs, confirm once,
recheck PR protection, then perform an atomic SHA-leased deletion.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from datetime import datetime, timezone

OWNER = 'miracleyacchi-lab'
FORK = OWNER + '/open-math-agents'
UPSTREAM = 'lefttosolve2/open-math-agents'
FORK_URL = 'https://github.com/' + FORK + '.git'
UPSTREAM_URL = 'https://github.com/' + UPSTREAM + '.git'
# Exact historical snapshots in the migrated ledger and December 1 archive.
CANDIDATES = dict(line.split() for line in '''research/friedland-combined-arm-circuits-20261130 6466f556f168b080546d45c62e49c53f7dd8992b
research/friedland-coordinatewise-plateau-20261129 245eda3356ca426f937761908db244929642b5cb
research/friedland-deficit-one-circuit-20261129 f01209fbaee4f5ca81d5075126d292ff66c590f6
research/friedland-deficit-two-vandermonde-20261130 b751eed16566fdd4866faabd1cfc46af89a540d4
research/friedland-five-five-all-rectangles-20261129 8f621fd13451e6673b9aac3434b3a099db4d1102
research/friedland-four-square-all-m-20261129 177483186fd46b9fd0a40be625f2094abe82e4cf
research/friedland-mixed-pencil-blocks-20261130 0dcb1d11fc01cdece008083b7fc0022fd479b418
research/friedland-multi-relation-partition-20261130 e39c111876be753b13ff9a2b21328c1560373344
research/friedland-near-critical-band-20261129 8ae7160fae0265ac62c9aa97d10c4e8b004a9e8d
research/friedland-rectangular-rank-plateaus-20261129 55ce4d2ce4ae719b4ba4f7fc283767f59268a09d
research/friedland-residue-seed-lift-20261130 44ae8b7ae3644f69d4ada4364d2f6eef4af48be2
research/friedland-seven-nine-rectangular-strip-20261129 992a9f9c3de0d1f1c4ab66ababa8246e1f6e812b
research/friedland-three-even-squares-20261129 f2da41dd0d20dd52e5950a9cd20ddf35cab45e11
research/erdos1052-leaf-integration-20261130 2e097d213e8b7e4447bcde38f84bdfc2da48dc40
research/erdos1052-five-divisors-forcing-ea0bc1d ea0bc1d7c2c09c41587e92f20c19d76d05c18a5c
research/erdos1052-bounded-exception-integration-4e083ca 4e083ca04741753b332511a8abee0e0e41d2d3cf
research/erdos1052-explicit-forest-bound-1cce877 1cce877913a7feb6de4df15d19a2cc4767dd21ae
research/erdos1052-intercept-support-forest-26c29e8 26c29e860ecabbe4c17f503d67c9d5a238317887
research/erdos1052-triangular-boundary-378456c 378456cea23de1fc2c0374bb6c5925e84e9a35de'''.splitlines())
PROTECTED = {'main','research/friedland-shared-ledger','research/erdos1052-shared-ledger',
    'research/math-results-submission-20261201',
    'reduction/erdos1052-h2-r2-forest-3fcc99e','reduction/friedland-seven-square-r1-20261201'}
SHA = re.compile(r'[0-9a-f]{40}\Z')
MAX_OBJECTS = 20000
MAX_MISSING = 2000
MAX_BYTES = 64*1024*1024
MAX_TOTAL = 256*1024*1024
ENV = dict(os.environ, GIT_TERMINAL_PROMPT='0', GH_PROMPT_DISABLED='1',
    GH_NO_UPDATE_NOTIFIER='1', GIT_NO_LAZY_FETCH='1', GIT_OPTIONAL_LOCKS='0')

class Stop(RuntimeError): pass

def call(args, *, data=None, timeout=60, out=None):
    try:
        p = subprocess.run(args, input=data, stdout=subprocess.PIPE if out is None else out,
                           stderr=subprocess.PIPE, env=ENV, timeout=timeout)
    except (subprocess.TimeoutExpired, OSError) as e:
        operation = args[5] if args[0]=='git' and len(args)>5 and args[1]=='-C' and args[3]=='-c' else args[0]+' '+args[1]
        raise Stop(f'{operation}: {type(e).__name__} after {timeout}s; no retry') from e
    if p.returncode:
        err = p.stderr.decode('utf-8', 'replace')
        raise Stop(f'{args[0]} {args[1]} exit {p.returncode}: {err[-1000:]}')
    return p.stdout if out is None else b''

def git(repo, *args, **kwargs):
    return call(['git','-C',str(repo),'-c','protocol.version=2',*args],**kwargs)

def gh_page(repo, **params):
    args=['gh','api','--method','GET','repos/'+repo+'/pulls']
    for k,v in params.items(): args += ['-f',f'{k}={v}']
    # Projection avoids retaining bodies, comments or credentials.
    args += ['--jq','[.[] | {number,head:.head.ref,head_repo:.head.repo.full_name,base:.base.ref,base_repo:.base.repo.full_name}]']
    v=json.loads(call(args))
    if not isinstance(v,list): raise Stop('Unexpected PR response')
    return v

def fork_pr_protection():
    keep=set(PROTECTED)
    for page in range(1,11):
        prs=gh_page(FORK,state='all',per_page=100,page=page)
        for p in prs:
            if p.get('head_repo')==FORK and p.get('head'): keep.add(p['head'])
            if p.get('base_repo')==FORK and p.get('base'): keep.add(p['base'])
        if len(prs)<100: return keep
    raise Stop('Fork PR list incomplete; no deletion')

def upstream_pr_exists(branch):
    return bool(gh_page(UPSTREAM,state='all',head=OWNER+':'+branch,per_page=1))

def heads(repo, candidates):
    if not candidates: return {}
    refs=['refs/heads/'+b for b in candidates]
    raw=git(repo,'ls-remote','--refs','--heads',FORK_URL,*refs)
    result={}
    for line in raw.decode().splitlines():
        sha,ref=line.split('\t')
        if not SHA.fullmatch(sha) or ref not in refs or ref in result:
            raise Stop('Unexpected remote ref')
        result[ref]=sha
    return {r[len('refs/heads/'):]:s for r,s in result.items()}

def rev(repo, ref): return git(repo,'rev-parse','--verify',ref).decode().strip()

def sha256(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024), b''): h.update(b)
    return h.hexdigest()

def check_repo(repo):
    if git(repo,'rev-parse','--is-shallow-repository').strip()!=b'false':
        raise Stop('Need the existing non-shallow open-math-submit clone')
    if git(repo,'rev-parse','--show-object-format').strip()!=b'sha1': raise Stop('Unexpected object format')
    if git(repo,'remote','get-url','origin').decode().strip()!=FORK_URL: raise Stop('Unexpected origin')
    if git(repo,'remote','get-url','--push','origin').decode().strip()!=FORK_URL: raise Stop('Unexpected push origin')
    if git(repo,'remote','get-url','upstream').decode().strip()!=UPSTREAM_URL: raise Stop('Unexpected upstream')
    return rev(repo,'refs/remotes/upstream/main^{commit}')

def objects(repo, tip, base):
    raw=git(repo,'rev-list','--objects','--no-object-names','--missing=print',tip,'^'+base)
    ids=set(); missing=set()
    for s in raw.decode().splitlines():
        absent=s.startswith('?'); s=s[1:] if absent else s
        if not SHA.fullmatch(s): raise Stop('Unexpected object list')
        ids.add(s)
        if absent: missing.add(s)
    if len(ids)>MAX_OBJECTS or len(missing)>MAX_MISSING:
        raise Stop('Object count exceeds safety budget')
    return ids, missing

def backup(repo, directory, branch, tip, upstream):
    # Only read local objects, including the explicitly selected legacy cache.
    # Do not create refs depending on temporary alternates or fetch remote objects.
    print('LOCAL_OBJECT_CHECK',branch,flush=True)
    if git(repo,'cat-file','-t',tip).strip()!=b'commit':
        raise Stop('Candidate commit not available locally')
    print('LOCAL_MERGE_BASE',branch,flush=True)
    bases=git(repo,'merge-base','--all',tip,upstream).decode().splitlines()
    if len(bases)!=1: raise Stop('No unique upstream prerequisite')
    base=bases[0]
    if base==tip: raise Stop('Already upstream-reachable; left unchanged in this batch')
    print('LOCAL_OBJECT_INVENTORY',branch,flush=True)
    ids,missing=objects(repo,tip,base)
    if missing: raise Stop(f'{len(missing)} objects missing locally; no remote fetch')
    inp=('\n'.join(sorted(ids))+'\n').encode()
    sizes=git(repo,'cat-file','--batch-check=%(objectname) %(objecttype) %(objectsize)',data=inp)
    parsed={}
    for line in sizes.decode().splitlines():
        bits=line.split()
        if len(bits)!=3 or not bits[2].isdigit(): raise Stop('Incomplete object inventory')
        parsed[bits[0]]=int(bits[2])
    if set(parsed)!=ids or sum(parsed.values())>MAX_BYTES: raise Stop('Uncompressed backup size exceeds cap')
    # Generate a self-contained pack for precisely the objects outside the prerequisite.
    # Do not allow external delta bases. Verify the indexed object set is exactly the inventory.
    print('LOCAL_PACK',branch,flush=True)
    outdir=directory/tip
    outdir.mkdir(exist_ok=False)
    pack=outdir/'unique.pack'
    with pack.open('xb') as f:
        git(repo,'pack-objects','--stdout','--no-reuse-delta','--no-reuse-object',data=inp,out=f,timeout=120)
    if pack.stat().st_size>MAX_BYTES: raise Stop('Packed backup exceeds cap')
    git(repo,'index-pack',str(pack),timeout=120)
    index=pack.with_suffix('.idx')
    found={line.split()[1] for line in git(repo,'show-index',data=index.read_bytes()).decode().splitlines()}
    if found!=ids: raise Stop('Backup pack object inventory mismatch')
    # Standard v2 bundle header, followed by the verified non-thin pack.
    bundle=outdir/'research.bundle'
    with bundle.open('xb') as f:
        f.write(f'# v2 git bundle\n-{base} upstream prerequisite\n{tip} refs/heads/{branch}\n\n'.encode())
        with pack.open('rb') as p: shutil.copyfileobj(p,f)
    git(repo,'bundle','verify',str(bundle),timeout=120)
    if git(repo,'bundle','list-heads',str(bundle)).decode().strip()!=f'{tip} refs/heads/{branch}':
        raise Stop('Bundle head mismatch')
    result={'branch':branch,'tip':tip,'base':base,'local_backup_ref':None,
            'bundle':str(bundle),'bundle_sha256':sha256(bundle),'bundle_bytes':bundle.stat().st_size,
            'unique_objects':len(ids),'unique_uncompressed_bytes':sum(parsed.values())}
    (outdir/'MANIFEST.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    pack.unlink(); index.unlink()
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,default=Path.home()/'open-math-submit')
    p.add_argument('--cache',type=Path,required=True,help='Existing legacy Git repository (read-only object source)')
    p.add_argument('--apply',action='store_true',help='Archive first; ask once before deleting exact refs')
    args=p.parse_args(); repo=args.repo.resolve(); upstream=check_repo(repo)
    cache=args.cache.resolve()
    if git(cache,'remote','get-url','origin').decode().strip()!=FORK_URL:
        raise Stop('Unexpected cache origin')
    cache_objects=Path(git(cache,'rev-parse','--path-format=absolute','--git-path','objects').decode().strip()).resolve()
    if not cache_objects.is_dir(): raise Stop('Local cache object directory missing')
    # Explicit alternate is process-local; neither clone configuration is changed.
    ENV['GIT_ALTERNATE_OBJECT_DIRECTORIES']=str(cache_objects)
    print('LOCAL_CACHE',cache_objects,flush=True)
    print('CHECK: 19 explicitly identified historical branches; all other refs excluded',flush=True)
    current=heads(repo,CANDIDATES)
    keep=fork_pr_protection()
    selected=[]
    for branch,expected in CANDIDATES.items():
        if branch in keep: print('KEEP_PR',branch,flush=True); continue
        if current.get(branch)!=expected: print('KEEP_MISSING_OR_CHANGED',branch,flush=True); continue
        if upstream_pr_exists(branch): print('KEEP_UPSTREAM_PR',branch,flush=True); continue
        print('ELIGIBLE_FOR_BACKUP',branch,expected,flush=True); selected.append((branch,expected))
    if not args.apply or not selected:
        print('NO_REMOTE_CHANGES; eligible:',len(selected)); return
    stamp=datetime.now(timezone.utc).strftime('%Y%m%d-%H%M%S')
    directory=Path(tempfile.mkdtemp(prefix='legacy-backup-'+stamp+'-',dir=Path.home()))
    print('BACKUP_DIRECTORY',directory,flush=True)
    records=[]
    for branch,tip in selected:
        print('ARCHIVING',branch,flush=True)
        try:
            record=backup(repo,directory,branch,tip,upstream)
            if sum(x['bundle_bytes'] for x in records)+record['bundle_bytes']>MAX_TOTAL:
                print('STOP_TOTAL_LIMIT',flush=True); break
            records.append(record)
            print('BACKUP_OK',branch,record['bundle_bytes'],flush=True)
        except Stop as e:
            print('SKIP_UNVERIFIED',branch,str(e),flush=True)
            continue
    (directory/'MANIFEST.json').write_text(json.dumps(records,indent=2)+'\n',encoding='utf-8')
    if not records:
        print('NO_REMOTE_CHANGES; no verified backups'); return
    print('\nThe following exact refs are eligible for deletion; other refs and all PRs are untouched:')
    for r in records: print(r['branch'],r['tip'],r['bundle_sha256'])
    if input('Type DELETE to delete ONLY these backed-up refs, or Enter to keep: ').strip()!='DELETE':
        print('NO_REMOTE_CHANGES; backups kept'); return
    # Fail closed on any incomplete/recently changed PR inventory, ref or backup.
    keep=fork_pr_protection()
    fresh=heads(repo,[r['branch'] for r in records])
    for r in records:
        b=r['branch']; file=Path(r['bundle'])
        if b in keep or fresh.get(b)!=r['tip'] or upstream_pr_exists(b) or sha256(file)!=r['bundle_sha256']:
            raise Stop('Recheck failed for '+b+'; no deletion')
        git(repo,'bundle','verify',str(file),timeout=120)
    # Compare-and-delete, not force-rewriting any commit. Atomic or no update.
    leases=['--force-with-lease=refs/heads/'+r['branch']+':'+r['tip'] for r in records]
    deletes=[':refs/heads/'+r['branch'] for r in records]
    print('DELETING_EXACT_BACKED_UP_REFS',flush=True)
    print(git(repo,'push','--atomic','--porcelain','--no-follow-tags','--recurse-submodules=no',
              *leases,FORK_URL,*deletes,timeout=120).decode('utf-8','replace'))
    remaining=heads(repo,[r['branch'] for r in records])
    if remaining: raise Stop('Post-check incomplete: refs still present: '+str(remaining))
    print('CLEANUP_COMPLETE',len(records),'refs; backup:',directory)
    print('Server object reclamation is not confirmed. Keep backup directory.')

if __name__=='__main__':
    try: main()
    except (Stop,ValueError,OSError,KeyError) as e:
        print('STOP:',e,flush=True)
        raise SystemExit(1)
