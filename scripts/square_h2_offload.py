#!/usr/bin/env python3
"""Bounded, exact-source GitHub offload for existing Square H2 modules.

No new axioms or native_decide substitution. Artifacts are compiled products,
not a source proof or an official submission. Remote success is distinct from
local replay. Only the existing research repository's named workflow is trusted.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import shutil
import subprocess
import tempfile
import zipfile

REPO = 'miracleyacchi-lab/open-math-research'
WORKFLOW = '.github/workflows/square-h2-desktop-offload.yml'
PREFIX = 'ResearchVerification.Friedland.SquareH2.'
ENV = ('lean-toolchain','lakefile.toml','lake-manifest.json',
       'lakefile.lean','leanpkg.toml','scripts/lean_preflight.py')
MAX_BATCH = 24
MAX_BYTES = 1024**3
DEFAULT = ["EvenSeeded10_16Part0FastChecks","EvenSeeded10_16Part1FastChecks","EvenSeeded10_16Part2FastChecks","EvenSeeded10_16Part3FastChecks","EvenSeeded10_16Part4FastChecks"]

def run(*cmd, cwd=None):
    return subprocess.check_output(cmd,cwd=cwd,text=True,timeout=180).strip()

def gh(*args):
    return json.loads(run('gh','api',*args))

def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def clean_module(name):
    if name.startswith('SquareH2.'):
        name=name[len('SquareH2.'):]
    if name.startswith(PREFIX):
        name=name[len(PREFIX):]
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',name):
        raise ValueError('invalid module '+name)
    return name

def source_path(name):
    return name.replace('.','/')+'.lean'

def imports(text):
    # Only Lean's initial import header, excluding nested block comments.
    stripped=[]; depth=0; i=0
    while i<len(text):
        if text.startswith('/-',i): depth+=1; i+=2
        elif depth and text.startswith('-/',i): depth-=1; i+=2
        elif depth:
            if text[i]=='\n': stripped.append('\n')
            i+=1
        elif text.startswith('--',i):
            j=text.find('\n',i)
            if j<0: break
            i=j
        else: stripped.append(text[i]); i+=1
    for line in ''.join(stripped).splitlines():
        line=line.strip()
        if not line or line in ('module','prelude'): continue
        m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(.+)',line)
        if not m: break
        for token in m.group(1).split():
            if token.startswith('ResearchVerification.'):
                if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',token):
                    raise ValueError('unsupported local import '+token)
                yield token

def source_closure(repo, module):
    visited={}; visiting=set()
    def visit(m):
        if m in visiting: raise ValueError('import cycle '+m)
        if m in visited: return
        visiting.add(m)
        p=source_path(m)
        text=(repo/p).read_text()
        for d in imports(text): visit(d)
        visited[m]=run('git','rev-parse','HEAD:'+p,cwd=repo)
        visiting.remove(m)
    visit(module)
    pins={}
    for p in ENV:
        if (repo/p).is_file():
            pins[p]=run('git','rev-parse','HEAD:'+p,cwd=repo)
    if not set(ENV[:3])<=pins.keys(): raise ValueError('missing pins')
    return {'modules':visited,'pins':pins}

def check_repo(repo):
    if run('git','status','--porcelain','--untracked-files=no',cwd=repo):
        raise ValueError('tracked checkout dirty')
    origin=run('git','remote','get-url','origin',cwd=repo)
    if origin not in (f'https://github.com/{REPO}.git',f'https://github.com/{REPO}',f'git@github.com:{REPO}.git'):
        raise ValueError('unexpected repository origin')

def describe(repo,name):
    name=clean_module(name)
    text=(repo/source_path(PREFIX+name)).read_text()
    ns=re.findall(r'^namespace\s+([A-Za-z0-9_.]+)\s*$',text,re.M)
    if len(ns)!=1 or not ns[0].startswith(PREFIX):
        raise ValueError('requires one exact SquareH2 namespace: '+name)
    # All public theorem/lemma declarations and explicit axiom audits.
    ds=list(dict.fromkeys(re.findall(r'^(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_]*)(?=\s|:)',text,re.M)
           +re.findall(r'^#print axioms\s+([A-Za-z_][A-Za-z0-9_]*)\s*$',text,re.M)))
    if not ds: raise ValueError('no explicit public declarations '+name)
    if len(ds)>128: raise ValueError('too many declarations '+name)
    return {'module':name,'namespace':ns[0][len(PREFIX):],
            'declarations':' '.join(ds),
            'resource':bool(re.search(r'(?:Rank\d*|Shape\d*|PackedCheck\d+|FastChecks),name))}

def select(repo):
    names=json.loads(os.environ.get('CUSTOM_CHECKS') or json.dumps(DEFAULT))
    if not isinstance(names,list) or not 1<=len(names)<=MAX_BATCH:
        raise ValueError('choose 1..24 modules')
    if len(set(names))!=len(names): raise ValueError('duplicate modules')
    items=[describe(repo,n) for n in names]
    if len({x['module'] for x in items})!=len(items):
        raise ValueError('duplicate normalized modules')
    with open(os.environ['GITHUB_OUTPUT'],'a') as f:
        f.write('checks='+json.dumps(items,separators=(',',':'))+'\n')

def deferred_names(report):
    if 'status_groups_frontcoded' in report and 'resource_deferred' in report['status_groups_frontcoded']:
        prev=''; out=[]
        for n,s in report['status_groups_frontcoded']['resource_deferred']:
            if not isinstance(n,int) or not 0<=n<=len(prev):
                raise ValueError('invalid frontcode')
            prev=prev[:n]+s; out.append(clean_module(prev))
    elif 'modules' in report:
        out=[clean_module(m) for m,v in report['modules'].items()
             if v.get('status')=='resource_deferred']
    else:
        out=[clean_module(m) for m in report['status_groups']['resource_deferred']]
    expected=report.get('counts',{}).get('resource_deferred',len(out))
    if len(out)!=expected or len(set(out))!=len(out):
        raise ValueError('incomplete resource inventory')
    return out

def plan(repo,report_path):
    report=json.loads(report_path.read_text())
    # Preserve all names, even modules whose source was superseded.
    names=deferred_names(report)
    batches=[]; excluded=[]
    for name in names:
        try: describe(repo,name)
        except (OSError,ValueError) as e: excluded.append({'module':name,'reason':str(e)})
        else:
            if not batches or len(batches[-1])==MAX_BATCH: batches.append([])
            batches[-1].append(name)
    print(json.dumps({'commit':report.get('commit'),'total':len(names),
                      'batches':batches,'requires_review':excluded},indent=2))

def allowed_artifact(name,modules):
    p=PurePosixPath(name)
    if p.is_absolute() or '..' in p.parts or str(p)!=name: return False
    for folder in ('.lake/build/lib/lean/','.lake/build/ir/'):
        if name.startswith(folder):
            rel=name[len(folder):]
            return any(rel.startswith(m.replace('.','/')+'.') for m in modules)
    return False

def pack(repo,module,evidence):
    check_repo(repo)
    if not module.startswith(PREFIX): raise ValueError('wrong workstream')
    closure=source_closure(repo,module)
    receipt=json.loads((evidence/'receipt.json').read_text())
    if receipt.get('status')!='remote_kernel_checked' or receipt['module']!=module:
        raise ValueError('no matching strict receipt')
    if receipt['commit']!=run('git','rev-parse','HEAD',cwd=repo):
        raise ValueError('receipt source mismatch')
    if receipt.get('declarations')!=[PREFIX+describe(repo,module)['namespace']+'.'+d
         for d in describe(repo,module)['declarations'].split()]:
        raise ValueError('incomplete axiom audit')
    paths={}
    total=0
    for m in closure['modules']:
        for folder in ('.lake/build/lib/lean/','.lake/build/ir/'):
            base=repo/(folder+m.replace('.','/'))
            for p in base.parent.glob(base.name+'.*'):
                if not p.is_file() or p.is_symlink(): continue
                name=p.relative_to(repo).as_posix()
                if not allowed_artifact(name,closure['modules']):
                    raise ValueError('unexpected artifact path')
                size=p.stat().st_size; total+=size
                if total>MAX_BYTES: raise ValueError('artifact exceeds 1 GiB cap')
                paths[name]={'size':size,'sha256':sha(p)}
    target='.lake/build/lib/lean/'+module.replace('.','/')+'.olean'
    if target not in paths: raise ValueError('missing exact target olean')
    archive=evidence/'compiled.zip'
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=1) as z:
        for name in sorted(paths): z.write(repo/name,name)
    obj={'schema':'square-h2-cache-v1','receipt_sha256':sha(evidence/'receipt.json'),
         'archive_sha256':sha(archive),'closure':closure,'files':paths,
         'lean_version':run('lake','env','lean','--version',cwd=repo),
         'lake_version':run('lake','--version',cwd=repo),'arch':platform.machine(),
         'system':platform.system()}
    (evidence/'cache-manifest.json').write_text(json.dumps(obj,indent=2)+'\n')
    print('PACKED_EXACT_CLOSURE',len(closure['modules']),len(paths),total)

def validate_archive(repo,evidence,receipt):
    manifest=json.loads((evidence/'cache-manifest.json').read_text())
    if manifest['schema']!='square-h2-cache-v1': raise ValueError('schema')
    if sha(evidence/'receipt.json')!=manifest['receipt_sha256'] or sha(evidence/'compiled.zip')!=manifest['archive_sha256']:
        raise ValueError('artifact hash mismatch')
    if manifest['closure']!=source_closure(repo,receipt['module']):
        raise ValueError('changed transitive Lean inputs; do not reuse')
    if (manifest['lean_version'],manifest['lake_version'],manifest['arch'],manifest['system'])!=(
        run('lake','env','lean','--version',cwd=repo),run('lake','--version',cwd=repo),
        platform.machine(),platform.system()):
        raise ValueError('toolchain/platform mismatch')
    for name,hashval in receipt['log_sha256'].items():
        if name not in ('build.log','kernel.log','axioms.log') or sha(evidence/name)!=hashval:
            raise ValueError('log hash mismatch')
    if set(receipt['log_sha256'])!={'build.log','kernel.log','axioms.log'}:
        raise ValueError('missing required verification log')
    files=manifest['files']
    total=sum(v['size'] for v in files.values())
    if total>MAX_BYTES or total<0 or shutil.disk_usage(repo).free<total+512*1024**2:
        raise ValueError('artifact exceeds disk policy')
    with zipfile.ZipFile(evidence/'compiled.zip') as z:
        entries=z.infolist()
        if len(entries)!=len(files) or {x.filename for x in entries}!=set(files):
            raise ValueError('archive inventory mismatch')
        # Stage and hash every regular entry before touching the existing cache.
        with tempfile.TemporaryDirectory(dir=repo/'.lake') as tmp:
            stage=Path(tmp); installed=0; conflicts=[]
            for e in entries:
                name=e.filename; info=files[name]
                if not allowed_artifact(name,manifest['closure']['modules']) or e.is_dir() or e.file_size!=info['size']:
                    raise ValueError('invalid archive member '+name)
                p=stage/name; p.parent.mkdir(parents=True,exist_ok=True)
                with z.open(e) as src,p.open('wb') as dst: shutil.copyfileobj(src,dst)
                if sha(p)!=info['sha256']: raise ValueError('compiled file hash mismatch')
            # Never overwrite an existing local product. If it differs, keep
            # the remote receipt as evidence but let Lake decide what to rebuild.
            for name in sorted(files):
                target=repo/name
                if any(x.is_symlink() for x in [target,*target.parents] if x!=repo.parent):
                    raise ValueError('symlink in destination')
                if target.exists():
                    if not target.is_file() or sha(target)!=files[name]['sha256']:
                        conflicts.append(name)
                    continue
                target.parent.mkdir(parents=True,exist_ok=True)
                (stage/name).replace(target); installed+=1
    print(json.dumps({'remote_verified':True,'local_kernel_replayed':False,
                      'installed_files':installed,'conflicts':conflicts}))
    return manifest,conflicts

def import_remote(repo,run_id,module,attempt,out):
    check_repo(repo)
    name=clean_module(module); module=PREFIX+name
    runinfo=gh(f'repos/{REPO}/actions/runs/{run_id}')
    if runinfo['path']!=WORKFLOW or runinfo['head_branch']!='main' or runinfo['head_repository']['full_name']!=REPO:
        raise ValueError('not the approved main workflow')
    jobs=gh(f'repos/{REPO}/actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100')['jobs']
    matches=[j for j in jobs if j['name'].startswith('module ('+name+',') and j['conclusion']=='success']
    if len(matches)!=1: raise ValueError('no successful exact module job')
    artifact=f'square-h2-offload-{name}-{attempt}'
    with tempfile.TemporaryDirectory() as tmp:
        evidence=Path(tmp)
        subprocess.run(['gh','run','download',str(run_id),'--repo',REPO,'--name',artifact,
                        '--dir',str(evidence)],check=True,timeout=300)
        receipt=json.loads((evidence/'receipt.json').read_text())
        if receipt.get('status')!='remote_kernel_checked' or receipt['module']!=module or receipt['commit']!=runinfo['head_sha'] or int(receipt['run_attempt'])!=attempt:
            raise ValueError('receipt mismatch')
        if receipt['commands']!=['lake build --wfail +'+module,'lake env leanchecker '+module]:
            raise ValueError('not the strict verification commands')
        ds=describe(repo,module)
        if receipt['declarations']!=[PREFIX+ds['namespace']+'.'+d for d in ds['declarations'].split()]:
            raise ValueError('declaration audit mismatch')
        manifest,conflicts=validate_archive(repo,evidence,receipt)
        out.mkdir(parents=True,exist_ok=True)
        record={'receipt':receipt,'manifest':manifest,'cache_conflicts':conflicts,
                'run_id':run_id,'attempt':attempt,'job_id':matches[0]['id'],
                'local_kernel_replayed':False}
        dst=out/(name+'-'+str(run_id)+'-'+str(attempt)+'.json')
        dst.write_text(json.dumps(record,indent=2)+'\n')
        print('REMOTE_RECEIPT',dst)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo',type=Path,default=Path.cwd())
    sub=ap.add_subparsers(dest='command',required=True)
    sub.add_parser('select')
    p=sub.add_parser('plan');p.add_argument('report',type=Path)
    p=sub.add_parser('pack');p.add_argument('--module',required=True);p.add_argument('--evidence',type=Path,required=True)
    p=sub.add_parser('import');p.add_argument('--run-id',type=int,required=True);p.add_argument('--module',required=True)
    p.add_argument('--attempt',type=int,default=1);p.add_argument('--out',type=Path,required=True)
    a=ap.parse_args();repo=a.repo.resolve()
    if a.command=='select': select(repo)
    elif a.command=='plan': plan(repo,a.report)
    elif a.command=='pack': pack(repo,a.module,a.evidence)
    else: import_remote(repo,a.run_id,a.module,a.attempt,a.out)

if __name__=='__main__': main()
,name))}

def select(repo):
    names=json.loads(os.environ.get('CUSTOM_CHECKS') or json.dumps(DEFAULT))
    if not isinstance(names,list) or not 1<=len(names)<=MAX_BATCH:
        raise ValueError('choose 1..24 modules')
    if len(set(names))!=len(names): raise ValueError('duplicate modules')
    items=[describe(repo,n) for n in names]
    if len({x['module'] for x in items})!=len(items):
        raise ValueError('duplicate normalized modules')
    with open(os.environ['GITHUB_OUTPUT'],'a') as f:
        f.write('checks='+json.dumps(items,separators=(',',':'))+'\n')

def deferred_names(report):
    if 'status_groups_frontcoded' in report and 'resource_deferred' in report['status_groups_frontcoded']:
        prev=''; out=[]
        for n,s in report['status_groups_frontcoded']['resource_deferred']:
            if not isinstance(n,int) or not 0<=n<=len(prev):
                raise ValueError('invalid frontcode')
            prev=prev[:n]+s; out.append(clean_module(prev))
    elif 'modules' in report:
        out=[clean_module(m) for m,v in report['modules'].items()
             if v.get('status')=='resource_deferred']
    else:
        out=[clean_module(m) for m in report['status_groups']['resource_deferred']]
    expected=report.get('counts',{}).get('resource_deferred',len(out))
    if len(out)!=expected or len(set(out))!=len(out):
        raise ValueError('incomplete resource inventory')
    return out

def plan(repo,report_path):
    report=json.loads(report_path.read_text())
    # Preserve all names, even modules whose source was superseded.
    names=deferred_names(report)
    batches=[]; excluded=[]
    for name in names:
        try: describe(repo,name)
        except (OSError,ValueError) as e: excluded.append({'module':name,'reason':str(e)})
        else:
            if not batches or len(batches[-1])==MAX_BATCH: batches.append([])
            batches[-1].append(name)
    print(json.dumps({'commit':report.get('commit'),'total':len(names),
                      'batches':batches,'requires_review':excluded},indent=2))

def allowed_artifact(name,modules):
    p=PurePosixPath(name)
    if p.is_absolute() or '..' in p.parts or str(p)!=name: return False
    for folder in ('.lake/build/lib/lean/','.lake/build/ir/'):
        if name.startswith(folder):
            rel=name[len(folder):]
            return any(rel.startswith(m.replace('.','/')+'.') for m in modules)
    return False

def pack(repo,module,evidence):
    check_repo(repo)
    if not module.startswith(PREFIX): raise ValueError('wrong workstream')
    closure=source_closure(repo,module)
    receipt=json.loads((evidence/'receipt.json').read_text())
    if receipt.get('status')!='remote_kernel_checked' or receipt['module']!=module:
        raise ValueError('no matching strict receipt')
    if receipt['commit']!=run('git','rev-parse','HEAD',cwd=repo):
        raise ValueError('receipt source mismatch')
    if receipt.get('declarations')!=[PREFIX+describe(repo,module)['namespace']+'.'+d
         for d in describe(repo,module)['declarations'].split()]:
        raise ValueError('incomplete axiom audit')
    paths={}
    total=0
    for m in closure['modules']:
        for folder in ('.lake/build/lib/lean/','.lake/build/ir/'):
            base=repo/(folder+m.replace('.','/'))
            for p in base.parent.glob(base.name+'.*'):
                if not p.is_file() or p.is_symlink(): continue
                name=p.relative_to(repo).as_posix()
                if not allowed_artifact(name,closure['modules']):
                    raise ValueError('unexpected artifact path')
                size=p.stat().st_size; total+=size
                if total>MAX_BYTES: raise ValueError('artifact exceeds 1 GiB cap')
                paths[name]={'size':size,'sha256':sha(p)}
    target='.lake/build/lib/lean/'+module.replace('.','/')+'.olean'
    if target not in paths: raise ValueError('missing exact target olean')
    archive=evidence/'compiled.zip'
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=1) as z:
        for name in sorted(paths): z.write(repo/name,name)
    obj={'schema':'square-h2-cache-v1','receipt_sha256':sha(evidence/'receipt.json'),
         'archive_sha256':sha(archive),'closure':closure,'files':paths,
         'lean_version':run('lake','env','lean','--version',cwd=repo),
         'lake_version':run('lake','--version',cwd=repo),'arch':platform.machine(),
         'system':platform.system()}
    (evidence/'cache-manifest.json').write_text(json.dumps(obj,indent=2)+'\n')
    print('PACKED_EXACT_CLOSURE',len(closure['modules']),len(paths),total)

def validate_archive(repo,evidence,receipt):
    manifest=json.loads((evidence/'cache-manifest.json').read_text())
    if manifest['schema']!='square-h2-cache-v1': raise ValueError('schema')
    if sha(evidence/'receipt.json')!=manifest['receipt_sha256'] or sha(evidence/'compiled.zip')!=manifest['archive_sha256']:
        raise ValueError('artifact hash mismatch')
    if manifest['closure']!=source_closure(repo,receipt['module']):
        raise ValueError('changed transitive Lean inputs; do not reuse')
    if (manifest['lean_version'],manifest['lake_version'],manifest['arch'],manifest['system'])!=(
        run('lake','env','lean','--version',cwd=repo),run('lake','--version',cwd=repo),
        platform.machine(),platform.system()):
        raise ValueError('toolchain/platform mismatch')
    for name,hashval in receipt['log_sha256'].items():
        if name not in ('build.log','kernel.log','axioms.log') or sha(evidence/name)!=hashval:
            raise ValueError('log hash mismatch')
    if set(receipt['log_sha256'])!={'build.log','kernel.log','axioms.log'}:
        raise ValueError('missing required verification log')
    files=manifest['files']
    total=sum(v['size'] for v in files.values())
    if total>MAX_BYTES or total<0 or shutil.disk_usage(repo).free<total+512*1024**2:
        raise ValueError('artifact exceeds disk policy')
    with zipfile.ZipFile(evidence/'compiled.zip') as z:
        entries=z.infolist()
        if len(entries)!=len(files) or {x.filename for x in entries}!=set(files):
            raise ValueError('archive inventory mismatch')
        # Stage and hash every regular entry before touching the existing cache.
        with tempfile.TemporaryDirectory(dir=repo/'.lake') as tmp:
            stage=Path(tmp); installed=0; conflicts=[]
            for e in entries:
                name=e.filename; info=files[name]
                if not allowed_artifact(name,manifest['closure']['modules']) or e.is_dir() or e.file_size!=info['size']:
                    raise ValueError('invalid archive member '+name)
                p=stage/name; p.parent.mkdir(parents=True,exist_ok=True)
                with z.open(e) as src,p.open('wb') as dst: shutil.copyfileobj(src,dst)
                if sha(p)!=info['sha256']: raise ValueError('compiled file hash mismatch')
            # Never overwrite an existing local product. If it differs, keep
            # the remote receipt as evidence but let Lake decide what to rebuild.
            for name in sorted(files):
                target=repo/name
                if any(x.is_symlink() for x in [target,*target.parents] if x!=repo.parent):
                    raise ValueError('symlink in destination')
                if target.exists():
                    if not target.is_file() or sha(target)!=files[name]['sha256']:
                        conflicts.append(name)
                    continue
                target.parent.mkdir(parents=True,exist_ok=True)
                (stage/name).replace(target); installed+=1
    print(json.dumps({'remote_verified':True,'local_kernel_replayed':False,
                      'installed_files':installed,'conflicts':conflicts}))
    return manifest,conflicts

def import_remote(repo,run_id,module,attempt,out):
    check_repo(repo)
    name=clean_module(module); module=PREFIX+name
    runinfo=gh(f'repos/{REPO}/actions/runs/{run_id}')
    if runinfo['path']!=WORKFLOW or runinfo['head_branch']!='main' or runinfo['head_repository']['full_name']!=REPO:
        raise ValueError('not the approved main workflow')
    jobs=gh(f'repos/{REPO}/actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100')['jobs']
    matches=[j for j in jobs if j['name'].startswith('module ('+name+',') and j['conclusion']=='success']
    if len(matches)!=1: raise ValueError('no successful exact module job')
    artifact=f'square-h2-offload-{name}-{attempt}'
    with tempfile.TemporaryDirectory() as tmp:
        evidence=Path(tmp)
        subprocess.run(['gh','run','download',str(run_id),'--repo',REPO,'--name',artifact,
                        '--dir',str(evidence)],check=True,timeout=300)
        receipt=json.loads((evidence/'receipt.json').read_text())
        if receipt.get('status')!='remote_kernel_checked' or receipt['module']!=module or receipt['commit']!=runinfo['head_sha'] or int(receipt['run_attempt'])!=attempt:
            raise ValueError('receipt mismatch')
        if receipt['commands']!=['lake build --wfail +'+module,'lake env leanchecker '+module]:
            raise ValueError('not the strict verification commands')
        ds=describe(repo,module)
        if receipt['declarations']!=[PREFIX+ds['namespace']+'.'+d for d in ds['declarations'].split()]:
            raise ValueError('declaration audit mismatch')
        manifest,conflicts=validate_archive(repo,evidence,receipt)
        out.mkdir(parents=True,exist_ok=True)
        record={'receipt':receipt,'manifest':manifest,'cache_conflicts':conflicts,
                'run_id':run_id,'attempt':attempt,'job_id':matches[0]['id'],
                'local_kernel_replayed':False}
        dst=out/(name+'-'+str(run_id)+'-'+str(attempt)+'.json')
        dst.write_text(json.dumps(record,indent=2)+'\n')
        print('REMOTE_RECEIPT',dst)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo',type=Path,default=Path.cwd())
    sub=ap.add_subparsers(dest='command',required=True)
    sub.add_parser('select')
    p=sub.add_parser('plan');p.add_argument('report',type=Path)
    p=sub.add_parser('pack');p.add_argument('--module',required=True);p.add_argument('--evidence',type=Path,required=True)
    p=sub.add_parser('import');p.add_argument('--run-id',type=int,required=True);p.add_argument('--module',required=True)
    p.add_argument('--attempt',type=int,default=1);p.add_argument('--out',type=Path,required=True)
    a=ap.parse_args();repo=a.repo.resolve()
    if a.command=='select': select(repo)
    elif a.command=='plan': plan(repo,a.report)
    elif a.command=='pack': pack(repo,a.module,a.evidence)
    else: import_remote(repo,a.run_id,a.module,a.attempt,a.out)

if __name__=='__main__': main()
