#!/usr/bin/env python3
"""Read-only Lean import probes and two hash invalidation tests on temporary files."""
import argparse, hashlib, json, os, subprocess, sys, tempfile, time
from pathlib import Path
HERE=Path(__file__).resolve().parent
END='CenteredTightFinal146'
GROUPS=[f'CenteredTightCheckGroup{i}145' for i in range(5)]
RAW='CenteredTightRaw141'
ERASE='CenteredTightErase143'
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mathlib',type=Path)
    ap.add_argument('release',type=Path,help='frozen release146 source/logs/sha manifest')
    ap.add_argument('--raw-source',type=Path,required=True)
    args=ap.parse_args()
    paths=[Path(p) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    initial=HERE/'centered146.dag.json'
    manifest=args.release/'SHA256SUMS'
    if hashlib.sha256(manifest.read_bytes()).hexdigest()!='27cf9fd8c76d8fedf7cf7f89bea64532318f795cd60d65cd785d20171574b2f0':
        raise SystemExit('not the frozen 146 release')
    for line in manifest.read_text().splitlines():
        h,n=line.split('  ',1)
        if hashlib.sha256((args.release/n).read_bytes()).hexdigest()!=h:
            raise SystemExit('archive hash mismatch: '+n)
    if hashlib.sha256(args.raw_source.read_bytes()).hexdigest()!=json.loads(initial.read_text())['research'][RAW]['source']:
        raise SystemExit('raw source hash mismatch')
    def inspect(extra=None,expect=()):
        env=dict(os.environ)
        if extra:env['LEAN_PATH']=str(extra)+os.pathsep+env['LEAN_PATH']
        command=[sys.executable,str(HERE/'inspect_imports.py'),
                 '--mathlib',str(args.mathlib),'--baseline',str(initial),END]
        now=time.monotonic()
        proc=subprocess.run(command,env=env,capture_output=True,text=True)
        elapsed=time.monotonic()-now
        r=json.loads(proc.stdout)
        got=r['changedIncludingConsumers']
        if proc.returncode!=(3 if expect else 0) or got!=sorted(expect):
            raise SystemExit(str((proc.returncode,got,expect))+proc.stderr)
        return r,dict(seconds=round(elapsed,4),exit=proc.returncode,wouldRebuild=got)
    r,none=inspect()
    def fixture(m,src,want):
        with tempfile.TemporaryDirectory(prefix='h3-cache-delta-') as d:
            t=Path(d)
            obj=next(p/(m+'.olean') for p in paths if (p/(m+'.olean')).is_file())
            (t/obj.name).write_bytes(obj.read_bytes())
            (t/(m+'.lean')).write_bytes(src.read_bytes()+b'\n-- temporary dependency invalidation test\n')
            return inspect(t,want)[1]
    only=fixture(GROUPS[0],args.release/(GROUPS[0]+'.lean'),[GROUPS[0],END])
    raw=fixture(RAW,args.raw_source,[RAW,ERASE,*GROUPS,END])
    records=[]
    for m in [ERASE,*GROUPS,END]:
        f=args.release/'logs'/(m+'.usage')
        records.extend(json.loads(s) for s in f.read_text().splitlines())
    if any(row['rc']!=0 for row in records):raise SystemExit('unexpected failed archived stage')
    pack=dict(frozenReleaseManifestSHA256=hashlib.sha256((args.release/'SHA256SUMS').read_bytes()).hexdigest(),
              endpointSignature=r['terminal'][END],resolvedResearchModules=len(r['research']),
              externalParts=len(r['external']),sourceBytes=sum(v['bytes'] for v in r['research'].values()),
              noNewerInputsWithUnchangedSources=not r['newerInputs'],
              actualArchiveMetrics=records,unchanged=none,oneGroupEdit=only,rawEdit=raw,
              newBuilds=0,note='Lean --deps only; temporary edits leave old objects untouched and cannot be used as proofs.')
    seen=set()
    research=r['research']
    def visit(m):
        if m not in seen:
            seen.add(m)
            for n in research[m]['imports']:visit(n)
    visit('CenteredTally137')
    pack['genericReuse']={'root':'CenteredTally137','modules':len(seen),
                          'sourceBytes':sum(research[m]['bytes'] for m in seen),
                          'distinctFixtureModules':sorted(set(research)-seen)}
    print(json.dumps(pack,ensure_ascii=False,indent=2))
if __name__=='__main__':main()
