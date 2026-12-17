#!/usr/bin/env python3
"""Offline H3 preflight, no PR. --fc is an explicit opt-in to the heavy official check."""
import argparse, hashlib, json, os, subprocess, sys, tempfile, time
from pathlib import Path
PIN = json.loads(Path(__file__).with_name('pin.json').read_text())
H3 = 'Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3'
CHILD = H3 + '.R1.H2'
DRAFT_SHA = 'b682e4e405c9ebd77c03f5cf3434fe9eef2e76a5aff67edb13fd0478db177b85'
def need(ok, message):
    if not ok: raise SystemExit(message)
def sha(data): return hashlib.sha256(data).hexdigest()
def git(p,*args):
    return subprocess.check_output(['git','-C',str(p),*args],text=True).strip()
def mem_available():
    return int(next(x.split()[1] for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')))
def measure(args,work,env,log):
    start=time.monotonic()
    with log.open('wb') as out:
        p=subprocess.Popen(args,cwd=work,env=env,stdout=out,stderr=subprocess.STDOUT)
        _,st,ru=os.wait4(p.pid,0)
        p.returncode=os.waitstatus_to_exitcode(st)
    return dict(exit=p.returncode,seconds=round(time.monotonic()-start,4),max_single_process_rss_KiB=ru.ru_maxrss)
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('official',type=Path,help='trusted Left to Solve source tree containing the pinned inputs')
    ap.add_argument('candidate',type=Path,help='direct H3 or H3.R1.H2 proof file, or unchanged Wave100 dry-run draft')
    ap.add_argument('--fc',type=Path,help='heavy: private disposable pinned formal-conjectures checkout with Mathlib cache')
    ap.add_argument('--out',type=Path,help='new output directory for heavy mode, outside the official checkout')
    a=ap.parse_args()
    data=a.candidate.read_bytes()
    draft=a.candidate.name==CHILD+'.R1.lean'
    need(a.candidate.name in (H3+'.lean',CHILD+'.lean') or (draft and sha(data)==DRAFT_SHA),'not an H3 candidate or pinned dry-run draft')
    rel=('reductions/' if draft else 'proofs/')+a.candidate.name
    need(len(data)<=524288,'over the 512 KiB cap')
    with tempfile.TemporaryDirectory(prefix='h3-check-') as tmp:
        stage=Path(tmp)
        for name,ref in PIN['files'].items():
            contents=(a.official/name).read_bytes()
            need(sha(contents)==ref['sha256'],'upstream content mismatch: '+name)
            (stage/name).parent.mkdir(parents=True,exist_ok=True)
            (stage/name).write_bytes(contents)
        (stage/rel).write_bytes(data)
        env={k:v for k,v in os.environ.items() if not k.startswith(('OMA_', 'LEAN_PATH', 'LEAN_SRC_PATH'))}
        lint=subprocess.run([sys.executable,'-I','tools/lint.py',rel,'data/catalog.json'],
                            cwd=stage,env=env,capture_output=True,text=True)
        need(lint.returncode==0,lint.stdout+lint.stderr)
        l=json.loads(lint.stdout)
        need(l['ok'] is True and l.get('polarity')=='proof' and l['problem']==a.candidate.stem,'not the intended proof polarity or id')
        expected_import='OMAReductions.R_'+(H3+'.R1' if draft or a.candidate.stem==CHILD else H3[:-3]).replace('.','_')
        need(l['imports']==expected_import,'unexpected theorem ancestor')
        result={'omaSnapshot':PIN['oma'],'checkedInputs':len(PIN['files']),'source':rel,'bytes':len(data),
                'sha256':sha(data),'lintOnlyOK':True,'parentImport':l['imports'],'theorem':l['theorem'],
                'kind':'conditional reduction, NOT a proof' if draft else 'proof candidate','checker':'NOT RUN'}
        if not a.fc:
            print(json.dumps(result,indent=2))
            return
        need(a.out and not a.out.exists(),'specify --out as a new, isolated evidence directory')
        need(os.environ.get('OMA_NO_LOCAL_CHECKS','0')=='0','local checker disabled on this runner')
        fc=a.fc.resolve()
        need(git(fc,'rev-parse','HEAD')==PIN['formalConjectures'],'formal-conjectures revision mismatch')
        need((fc/'lean-toolchain').read_text().strip()==PIN['lean'],'Lean toolchain mismatch')
        need(sha((fc/'lake-manifest.json').read_bytes())==PIN['manifest_sha256'],'manifest mismatch')
        math=fc/'.lake/packages/mathlib'
        need(git(math,'rev-parse','HEAD')==PIN['mathlib'],'Mathlib revision mismatch')
        need((math/'.lake/build/lib/lean/Mathlib.olean').is_file(),'warm Mathlib first')
        need(mem_available()>=14*1024*1024,'local conservative guard: use an isolated machine with >=14 GiB available; not an official limit')
        out=a.out.resolve()
        for repo in (a.official.resolve(),fc):
            need(not out.is_relative_to(repo),'keep logs outside the build trees')
        out.mkdir(parents=True)
        env.update(OMA_FC=str(fc),OMA_LINT_MERGED='1',LEAN_NUM_THREADS='1')
        dest=out/'verdict.json'
        m=measure(['bash','tools/check.sh',rel,str(dest)],stage,env,out/'checker.log')
        verdict=json.loads(dest.read_text()) if dest.is_file() and dest.stat().st_size else {}
        result['checker']={**m, 'verdict':verdict.get('verdict','inconclusive'),'reason':verdict.get('reason','no verdict')}
        (out/'measurement.json').write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result,indent=2))
        need(m['exit']==0 and verdict.get('verdict')=='accepted' and verdict.get('theorem')==l['theorem'],
             'No verified local acceptance; inspect verdict and logs.')
if __name__=='__main__':main()
