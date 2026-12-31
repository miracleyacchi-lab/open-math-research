#!/usr/bin/env python3
"""One original retained N.2 r126 relabeled fixed seed only. No seed search.
Two separate authorized phases: compressed supplied certificate generation,
then independent product validation (no elimination). No Lean proof claim.
"""
from pathlib import Path
import argparse,hashlib,json,fcntl,re,shutil,subprocess,sys,gzip
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();CAP=24*1024*1024;DISK=1717986918;RESERVE=40*1024*1024
MON_PIN='30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66';OLD_PIN='bf7083af11ff4eb729d3cabed96ff08e82d0586ada8723d3bc693b25665b700a';AUDIT_PIN='c79d8f500cfb4d30d73fc8a00aede384052397e44422be28974238c5aa46662f';K=[13,13,70,126,43];P=1000003

def verify(m,h,root=None):
 assert SHA(m)==h;d=m.parent.resolve() if root is None else root.resolve();r={}
 for line in m.read_text().splitlines():
  s,n=line.split('  ',1);p=(d/n).resolve();assert p.is_relative_to(d) and p!=m.resolve() and n not in r and SHA(p)==s;r[n]=s
 return r

def raw_read(p):
 with gzip.open(p,'rb') as f:raw=f.read(CAP+1)
 assert len(raw)<=CAP;return raw

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--workspace',type=Path,required=True);ap.add_argument('--source-manifest-sha256',required=True);ap.add_argument('--phase',choices=['extract','product-audit'],required=True);ap.add_argument('--output',type=Path,required=True);ap.add_argument('--input-dir',type=Path);ap.add_argument('--input-manifest-sha256');ap.add_argument('--authorization',choices=['parent-approved-one-fixed-r126-n2-relabeled-seed-extraction-only','parent-approved-supplied-r126-n2-relabeled-products-only']);ap.add_argument('--plan-only',action='store_true');a=ap.parse_args()
 R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';D=Path(__file__).resolve().parent;W=a.output.resolve();assert D.is_relative_to(G) and W.is_relative_to(G) and W.name.startswith('r126-') and not W.exists();verify(D/'SOURCE.sha256',a.source_manifest_sha256)
 audit=G/'fa1313-r119-r126-paper-fallback-source2039-v1';verify(audit/'SOURCE.sha256',AUDIT_PIN);verify(audit/'MATH-SUPPLEMENT.sha256','52d2cfb4c372458b4b530bbb4d6bd11ae3afdaa3639223a9357f49e6d23181f8')
 m=json.loads((D/'RESOURCE-AND-ORIGINAL-INPUT.json').read_text());assert m['key']==K and m['prime']==P and m['seed']==m['pass']==1 and m['raw_cap_bytes']==CAP and m['conservative_raw_bytes']<CAP
 for n,h in m['pin_mathematics'].items():assert SHA((R/n).resolve())==h
 original=D/'FAN2OriginalR126RelabeledFixedSeedExtract2039.cpp';old=G/'r219-fixed-seed-stream-source2039-v1/FAR5OriginalP4R219FixedSeedExtract2039.cpp';assert SHA(old)==OLD_PIN and SHA(original)==m['new_fixed_source_sha256'];prefix=old.read_text().split('struct Case {')[0];assert original.read_text().split('// Exact N.2 upper fixed seed.')[0]==prefix+'\n' and hashlib.sha256(prefix.encode()).hexdigest()==m['unchanged_prefix_sha256']
 checker=D/'R126IndependentRelabeledSuppliedProductsGzip2039.py';assert SHA(checker)==m['independent_source_sha256'];mon=R/'h3-dot-integration-candidates/run_monitored.py';assert SHA(mon)==MON_PIN
 if a.plan_only:
  assert a.authorization is None and a.input_dir is None and a.input_manifest_sha256 is None;print(json.dumps(m,indent=2));print('READ-ONLY PINNED SOURCE PLAN PASS, no compile/extraction/audit/lock');return
 assert (a.phase,a.authorization) in [('extract','parent-approved-one-fixed-r126-n2-relabeled-seed-extraction-only'),('product-audit','parent-approved-supplied-r126-n2-relabeled-products-only')]
 lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 def gate():
  mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=3145728 and free>=DISK+RESERVE;return mem,free
 mem,free=gate();W.mkdir();(W/'RESOURCE-GATE.json').write_text(json.dumps(dict(phase=a.phase,available_kib=mem,free_bytes=free,disk_floor_bytes=DISK,reserved_bytes=RESERVE,source_manifest_sha256=a.source_manifest_sha256,raw_cap_bytes=CAP,key=K,prime=P,seed=1,scope='certificate generation only' if a.phase=='extract' else 'supplied exact products only; no elimination'),indent=2)+'\n')
 def run(cmd,label,seconds):
  gate();log=W/label
  with log.open('x') as f:rc=subprocess.run([sys.executable,str(mon),str(seconds),*map(str,cmd)],cwd=W,stdout=f,stderr=subprocess.STDOUT).returncode
  print(label,'exit',rc,flush=True);assert rc==0 and re.search(r'^monitored_exit=0(?:\s|$)',log.read_text(),re.M);return log
 try:
  if a.phase=='extract':
   assert a.input_dir is None and a.input_manifest_sha256 is None
   binary=W/'r126-n2-relabeled-fixed-seed';run(['bash','-c','ulimit -v 1048576; exec /usr/bin/g++ -std=c++17 -O2 "$1" -o "$2"','r126-compile',original,binary],'compile.log',45);assert binary.is_file() and binary.stat().st_size<2*1024*1024
   partial=W/'certificate.json.gz.partial';err=W/'extractor.stderr.log';compress=D/'stream_r126_gzip2039.py'
   stream=run(['bash','-c','set -o pipefail; ulimit -v 1048576; H3_N2_R126_RELABELED_EXTRACT_APPROVED=1 "$1" r126 2>"$2" | "$3" "$4" "$5"','r126-one-fixed-seed',binary,err,sys.executable,compress,partial],'extract.log',120)
   raw=raw_read(partial);j=json.loads(raw);assert j['key']==K and j['prime']==P and j['seed']==j['pass']==1 and len(j['Xactive'])==len(j['Yactive'])==43 and len(j['I_a'])==len(j['I_b'])==86 and len(j['arms'])==43 and len(j['dedicated'])==19 and j['draws']==1277 and all('paper' in d for d in j['dedicated'])
   assert [(t['n'],t['k'],t['q'],len(t['stages'])) for t in j['tests']]==[(43,19,24,19),(40,18,22,18)]
   receipt=next(json.loads(l) for l in stream.read_text().splitlines() if l.startswith('{"raw_bytes":'));assert receipt['raw_bytes']==len(raw) and receipt['raw_sha256']==hashlib.sha256(raw).hexdigest() and receipt['gzip_bytes']==partial.stat().st_size and receipt['gzip_sha256']==SHA(partial)
   cert=W/'certificate.json.gz';assert not cert.exists();partial.rename(cert);receipt.update(key=K,prime=P,seed=1,pass_number=1,extractor_binary_sha256=SHA(binary),original_source_sha256=SHA(original),status='One exact original N.2 relabeled fixed seed certificate generated, structural checks only; independent product audit and formal proof not done.')
   (W/'EXTRACT-RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
  else:
   assert a.input_dir and a.input_manifest_sha256;I=a.input_dir.resolve();assert I.is_relative_to(G) and I!=W;mp=verify(I/'EXTRACT-ACCEPTED.sha256',a.input_manifest_sha256);rec=json.loads((I/'EXTRACT-RECEIPT.json').read_text());cert=I/'certificate.json.gz';assert mp[cert.name]==SHA(cert)==rec['gzip_sha256'] and cert.stat().st_size==rec['gzip_bytes'] and rec['key']==K and rec['prime']==P and rec['seed']==rec['pass_number']==1 and rec['original_source_sha256']==SHA(original)
   raw=raw_read(cert);assert hashlib.sha256(raw).hexdigest()==rec['raw_sha256'] and len(raw)==rec['raw_bytes'];del raw
   log=run(['bash','-c','ulimit -v 1572864; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 H3_N2_R126_RELABELED_EXTRACT_APPROVED=1; exec "$1" "$2" r126 "$3"','r126-fixed-products-only',sys.executable,checker,cert],'independent-products.log',120);t=log.read_text();assert rec['raw_sha256'] in t and 'Exact integer/product replay only; no Lean/GridSpan or true residual claimed' in t and all(chr(34)+n+chr(34)+': '+str(v) in t for n,v in [('draws',1277),('full_marks',126),('full_cells',169),('full_owner_projection_products',43)])
   (W/'PRODUCT-AUDIT-RECEIPT.json').write_text(json.dumps(dict(scope='actual supplied products only; no formal proof acceptance',input_dir=str(I.relative_to(R)),input_manifest_sha256=a.input_manifest_sha256,compressed_sha256=rec['gzip_sha256'],raw_sha256=rec['raw_sha256'],checker_sha256=SHA(checker)),indent=2)+'\n')
 except BaseException:
  out=W/'BLOCKED.sha256';out.write_text(''.join(f'{SHA(x)}  {x.name}\n' for x in sorted(W.iterdir()) if x.is_file() and x!=out));raise
 out=W/('EXTRACT-ACCEPTED.sha256' if a.phase=='extract' else 'PRODUCT-AUDIT-ACCEPTED.sha256');out.write_text(''.join(f'{SHA(x)}  {x.name}\n' for x in sorted(W.iterdir()) if x.is_file() and x!=out));print('Exact original fixed r126 N2 relabeled phase',a.phase,'manifest',SHA(out),'; NOT LEAN PROOF',flush=True)
if __name__=='__main__':main()
