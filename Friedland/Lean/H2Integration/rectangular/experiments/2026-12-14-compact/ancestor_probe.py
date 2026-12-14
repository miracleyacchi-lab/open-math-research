#!/usr/bin/env python3
"""Pinned shared-ancestor A/B probe. The compact run is NEVER an official verdict."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, time

BASE = Path('Friedland/Lean/H2Integration')
EXPERIMENT = BASE/'rectangular/experiments/2026-12-14-compact/SharedAncestorIntervals_UNVERIFIED.lean.txt'
MANIFEST = BASE/'partial/evidence/manifest.json'
FETCHER = BASE/'partial/fetch_pinned.py'
STEM = 'Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2'
ANCESTOR = 'reductions/'+STEM+'.lean'
ROOT = 'reductions/'+STEM+'.H2.R1.H2.R2.lean'
MODULE = 'OMAReductions.R_'+STEM.replace('.','_')
DECL = 'OMA.R_'+STEM.replace('.','_')+'.main'
PINS = {MANIFEST:'4a370d104ed7be5acc199dc300e1f9c2bb4a265a', FETCHER:'69b2191203f9fc2568de203fea498153f99d2fc8', EXPERIMENT:'3083fda4d7c1679114f124957b67ea3e8b01cba2'}
FC_PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'

def blob(b):
    return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def sha(b): return hashlib.sha256(b).hexdigest()
def require(ok,msg):
    if not ok: raise ValueError(msg)
def save(p,d):
    tmp=p.with_suffix('.tmp');tmp.write_text(json.dumps(d,indent=2)+'\n');tmp.replace(p)
def git_head(p): return subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()
def check_inputs(repo,fc):
    for rel,h in PINS.items(): require(blob((repo/rel).read_bytes())==h,'Changed pinned file '+str(rel))
    m=json.loads((repo/MANIFEST).read_bytes())
    require(m['formal_conjectures']==FC_PIN and git_head(fc)==FC_PIN,'Wrong formal-conjectures revision')
    for rel in ['lean-toolchain','lake-manifest.json']:
        b=subprocess.check_output(['git','-C',str(fc),'show','HEAD:'+rel]);require((fc/rel).read_bytes()==b,'Changed dependency pin '+rel)
    require(blob((repo/BASE/'partial'/ROOT).read_bytes())==m['submission'][ROOT],'Changed root reduction')
    return m

def prepare(repo,stage,m,variant):
    subprocess.run(['python3','-B',str(repo/FETCHER),str(stage)],check=True)
    for rel,h in m['official_inputs'].items(): require(blob((stage/rel).read_bytes())==h,'Changed official file '+rel)
    if variant=='compact': shutil.copyfile(repo/EXPERIMENT,stage/ANCESTOR)
    (stage/ROOT).parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(repo/BASE/'partial'/ROOT,stage/ROOT)
    return {p:blob((stage/p).read_bytes()) for p in [*m['official_inputs'],ROOT]}

def timed(cmd,cwd,env,log):
    start=time.monotonic()
    with log.open('w') as f:
        r=subprocess.run(['/usr/bin/time','-v',*cmd],cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT)
    return {'returncode':r.returncode,'wall_seconds':round(time.monotonic()-start,3),'log_sha256':sha(log.read_bytes())}

def allowed_axioms(s):
    import re
    m=re.search(r"'"+re.escape(DECL)+r"' depends on axioms: \[([^\]]*)\]",s,re.S)
    return bool(m and {v.strip() for v in m[1].split(',') if v.strip()} <= {'propext','Classical.choice','Quot.sound'}) or ("'"+DECL+"' does not depend on any axioms") in s

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('research',type=Path);p.add_argument('fc',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--variant',choices=['original','compact'],required=True);a=p.parse_args()
    repo,fc,out=map(Path.resolve,(a.research,a.fc,a.out))
    require(not out.exists(),'Use a fresh output directory; previous evidence is immutable')
    m=check_inputs(repo,fc);out.mkdir(parents=True);stage=out/'stage';stage.mkdir()
    env=dict(os.environ,OMA_FC=str(fc),OMA_LINT_MERGED='1',LEAN_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1')
    # An inherited template could redirect the official checker into a different project.
    for k in ('OMA_FC_TEMPLATE','OMA_FC_SHARED_SOURCES','LEAN_PATH'):env.pop(k,None)
    ver=subprocess.check_output(['lean','--version'],cwd=fc,env=env,text=True).strip();require('version 4.33.1,' in ver,'Wrong Lean')
    inputs=prepare(repo,stage,m,a.variant)
    result={'schema':'friedland-h2-ancestor-probe-v1','variant':a.variant,'official_inputs_unmodified':a.variant=='original','official_submission':False,'research_commit':git_head(repo),'fc_commit':FC_PIN,'lean_version':ver,'inputs':inputs,'target':ROOT,'runner':os.getenv('GITHUB_RUN_ID','local'),'status':'running'}
    save(out/'receipt.json',result)
    result['checker']=timed(['bash','tools/check.sh',ROOT,'verdict.json'],stage,env,out/'checker.log')
    verdict=stage/'verdict.json'
    try: result['verdict']=json.loads(verdict.read_bytes()) if verdict.exists() else {}
    except (ValueError,OSError):result['verdict']={}
    v=result['verdict'];accepted=result['checker']['returncode']==0 and v.get('verdict')=='accepted' and v.get('file')==ROOT
    result['status']='checker_passed' if accepted else 'checker_not_passed';save(out/'receipt.json',result)
    if not accepted: return 1
    # Additional replay of the exact staged ancestor. No direct proof success is
    # inferred from a mere olean's existence or the child check alone.
    staged=fc/'OMAReductions'/('R_'+STEM.replace('.','_')+'.lean')
    if not staged.is_file() or blob(staged.read_bytes())!=inputs[ANCESTOR]:
        result['status']='checker_passed_stage_not_byte_identical';save(out/'receipt.json',result);return 2
    result['kernel']=timed(['lake','env','leanchecker','--verbose',MODULE],fc,env,out/'kernel.log');save(out/'receipt.json',result)
    if result['kernel']['returncode']!=0:return 2
    ax=out/'AncestorAxioms.lean';ax.write_text(f'import {MODULE}\n#print axioms {DECL}\n')
    result['axioms']=timed(['lake','env','lean',str(ax)],fc,env,out/'axioms.log')
    result['axiom_allowlist_ok']=result['axioms']['returncode']==0 and allowed_axioms((out/'axioms.log').read_text())
    result['status']='strict_probe_passed' if result['axiom_allowlist_ok'] else 'axiom_audit_failed'
    save(out/'receipt.json',result);return 0 if result['axiom_allowlist_ok'] else 2

if __name__=='__main__':raise SystemExit(main())
