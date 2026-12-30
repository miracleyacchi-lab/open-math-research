#!/usr/bin/env python3
"""Actual old JDirect three roots raw-only compare/family phase, requires explicit approval.
No target import, addDecl, proof evaluation, or repeat of root census.
"""
from pathlib import Path
import argparse,csv,hashlib,json,fcntl,re,subprocess,sys,shutil
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PINS={'source':'7653764847fd936a3e4ef8526ade47b1996dca368ef075a21650cacbfeb223cc','metadata':'f39faee80bbd1bf2442c23cfd00863c8935f6062bad0612a8fec33620e166fda','raw':'c4c892b5fe8098230f683bff1971329c9bd72055cf31e086edf918a1e1bd822e','prep':'073e543c9de6498cd2f215fc900936c45eb607c9d2e7600df0b1d5828949baf3','inv':'0d47db52e48b3903b922d86ab1334cc8e637c39b5b019087308a0c80b72ff496','prep_json':'62e07273e66130c788bb85b6de1038d12b13fffa17c3134f6c6c260fbbfe7ad7','raw_log':'21181926810a4bcd5c13b7ea23d9c2a85777f29e0ae1cf1fe66788308d9a8f73','compare':'2b3e2a5c6332739ebd9122a21ac7be05c1317a5d82eef2d2c33944415f797a15','gen':'8743f2ed0a3c0a016f07b248843b3cdeaa51ef330483acffac02a65f045fc336','monitor':'30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66'}
def check_manifest(m,pin):
 assert SHA(m)==pin;seen=set();d=m.parent.resolve()
 for line in m.read_text().splitlines():
  h,n=line.split('  ',1);p=(d/n).resolve();assert p.is_relative_to(d) and p!=m.resolve() and n not in seen and SHA(p)==h;seen.add(n)
 return seen

def main():
 pa=argparse.ArgumentParser(description=__doc__);pa.add_argument('--workspace',type=Path,required=True);pa.add_argument('--output',type=Path,required=True);pa.add_argument('--authorization',required=True,choices=['parent-approved-old-jdirect-exact-11-and-families-only']);a=pa.parse_args();R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';W=a.output.resolve();assert W.is_relative_to(G) and not W.exists()
 S=G/'jdirect-low-three-source-plan2039-v5';I=S/'metadata';D=G/'jdirect-low-three-roots93-94-96-raw-census2039-v5';P=G/'jdirect-low-three-raw-prep2039-v5'
 check_manifest(S/'SOURCE.sha256',PINS['source']); check_manifest(I/'SOURCE-HEADER-PLAN.sha256',PINS['metadata']);check_manifest(D/'RAW-ONLY.sha256',PINS['raw']);check_manifest(P/'SOURCE.sha256',PINS['prep'])
 assert SHA(D/'raw.log')==PINS['raw_log'] and SHA(P/'RAW-PREP.json')==PINS['prep_json'] and SHA(I/'provider-census.json')==PINS['inv']
 assert re.search(r'^monitored_exit=0(?:\s|$)',(D/'raw.log').read_text(),re.M) and (D/'raw.status.txt').read_text()=='raw_exit=0\n'
 J=json.loads((I/'provider-census.json').read_text());q=json.loads((P/'RAW-PREP.json').read_text());assert q['inventory_sha256']==PINS['inv'] and q['raw_census_sha256']==PINS['raw_log'] and q['selected_count']==1603 and q['pending_terminal_count']==11 and q['missing_count']==905 and len(q['baseF'])==4 and q['headers_verified']==108 and not q['known_project_name_hits'] and not q['suspicious_project_prefix_unresolved']
 assert J['accepted_terminal_names']==4144 and set(J['roots'])==set(q['root_names'])=={'FACombo.j13','FAReal1317.grid_span_13_13_30_94','FACombo.grid_13_13_31_96'} and all(x['kind'] in ('theorem','def') for x in q['selected'].values())
 # Current exact immutable base pins and original provider bytes/routes.
 assert SHA(R/J['accepted_F_object'])==J['accepted_F_sha256']
 for x in J['accepted_terminal_stages']:
  p=(R/x['stage_dir']).resolve(); assert p.is_relative_to(R) and SHA(p/x['object'])==x['object_sha256'];check_manifest(p/x['manifest'],x['manifest_sha256']);assert {'strict_exit=0','K_exit=0'}<=set((p/'stage.status.txt').read_text().splitlines())
 inv={};paths=[];total=0
 for z in csv.DictReader((I/'providers.relative.tsv').read_text().splitlines(),delimiter='\t'):
  p=(R/z['object_relative']).resolve();assert p.is_relative_to(R) and p not in inv and SHA(p)==z['sha256'] and p.stat().st_size==int(z['bytes']);inv[p]=z;paths.append(str(R/z['object_relative']));total+=p.stat().st_size
 assert len(paths)==108 and total==66775880 and paths==(D/'providers.absolute.txt').read_text().splitlines()
 groups=q['terminal_groups'];assert len(groups)==1 and groups[0]['names']==11;g=groups[0];mp=P/g['map'];assert SHA(mp)==g['map_sha256']=='23cceb632d1a9d99e73ed1018571cbc28ea077c99aeb7159686623f18b57fa34';actual=(R/g['actual_object_relative']).resolve();assert actual.is_relative_to(R) and SHA(actual)==g['actual_object_sha256']=='b434b29282d73706adbbb983e18db2eb8a3ae19ac678f7ed50c582dad674ca0b';mapping=dict(l.split('\t') for l in mp.read_text().splitlines());assert len(mapping)==11 and all(Path(x).resolve() in inv for x in mapping.values())
 comp=G/'RawFA1335DPTerminalsIdentity2039-v2.lean';gen=G/'RawFA1335GeneratedFamilyCensus2039.lean';mon=R/'h3-dot-integration-candidates/run_monitored.py';assert SHA(comp)==PINS['compare'] and SHA(gen)==PINS['gen'] and SHA(mon)==PINS['monitor']
 lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 def gate():
  mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=3145728 and free>=1717986918;return mem,free
 mem,free=gate();W.mkdir();(W/'RUN-PLAN.json').write_text(json.dumps({'scope':'CORE RAW ONLY exact 11 DP-A literal AST comparisons and one generated-family census of the 1603 reached selected declarations. No proof checking and no repeat root census.','pins':PINS,'cap_mib':1536,'timeout_each_s':75,'mem_available_kib':mem,'free_disk_bytes':free},indent=2)+'\n')
 B=R/'h3-dot-base-recovery/base/v'
 def run(tool,args,name):
  gate(); logfile=W/(name+'.log');cmd=['bash','-c','cd "$1";source env65.sh;shift;exec "$@"','jdirect-compare-only',str(B),sys.executable,str(mon),'75','lean','-j1','-M1536','--run',str(tool),*map(str,args)]
  with logfile.open('x') as f:rc=subprocess.run(cmd,cwd=W,stdout=f,stderr=subprocess.STDOUT).returncode
  (W/(name+'.status.txt')).write_text(f'raw_exit={rc}\n');assert rc==0 and re.search(r'^monitored_exit=0(?:\s|$)',logfile.read_text(),re.M);return logfile
 try:
  log=run(comp,[mp,actual],'terminal-01-literal-compare');txt=log.read_text();assert re.search(r'^COMPARE_TOTAL\t11\tmismatches=0$',txt,re.M)
  done={}
  for line in txt.splitlines():
   f=line.split('\t')
   if f[0]=='COMPARE':assert len(f)==6 and f[1] not in done and f[1] in mapping and f[2]=='EXACT_LITERAL' and Path(f[4]).resolve()==Path(mapping[f[1]]).resolve() and Path(f[5]).resolve()==actual;done[f[1]]=f
  assert done.keys()==mapping.keys()
  (W/'COMPARISON-SPEC.json').write_text(json.dumps([{'map':g['map'],'log':str(log.relative_to(R)),'sha256':SHA(log)}],indent=2)+'\n')
  log=run(gen,[P/'selected-names.txt',D/'providers.absolute.txt'],'generated-family-graph');txt=log.read_text();assert re.search(r'^COUNT\t1603$',txt,re.M) and not re.search(r'^GEN\t',txt,re.M)
 finally:
  seal=W/'RAW-ONLY.sha256';seal.write_text(''.join(f'{SHA(p)}  {p.name}\n' for p in sorted(W.iterdir()) if p.is_file() and p!=seal));print('RAW ONLY manifest',SHA(seal),flush=True)
 print('EXACT raw-only compare and generated census returned, no proof acceptance. Separate seal/stage plan and actual import-only preflight mandatory.')
if __name__=='__main__':main()
