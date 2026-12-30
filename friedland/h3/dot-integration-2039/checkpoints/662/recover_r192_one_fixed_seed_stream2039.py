#!/usr/bin/env python3
"""Two separately authorized ORIGINAL r192 phases, no existing proof replay.
extract: one historical fixed seed certificate generation only, compressed stdout,
no independent product audit or Lean. product-audit: supplied exact products only,
no new elimination or rank/seed search. No r207 support.
"""
from pathlib import Path
import argparse,hashlib,json,fcntl,re,shutil,subprocess,sys,gzip,os
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest(); CAP=16*1024*1024; DISK=1717986918; RESERVE=32*1024*1024
ORIGINAL_PIN='91a9cdf670cde3c7af956addea421c1844295152a4039ff2a5bd0a0c5b74a0aa'; MON_PIN='30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66'; PRIOR_PIN='5f084143fbc5b6714fb63f848a39d793700d695b299250ce4ec04a1e23275ad6'
def verify(m,h):
    assert SHA(m)==h;d=m.parent.resolve();r={}
    for line in m.read_text().splitlines():
        s,n=line.split('  ',1);p=(d/n).resolve();assert p.is_relative_to(d) and p!=m.resolve() and n not in r and SHA(p)==s;r[n]=s
    return r

def raw_read(p):
    with gzip.open(p,'rb') as f:raw=f.read(CAP+1)
    assert len(raw)<=CAP;return raw

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--source-manifest-sha256',required=True);p.add_argument('--phase',choices=['extract','product-audit'],required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--input-dir',type=Path);p.add_argument('--input-manifest-sha256');p.add_argument('--authorization',choices=['parent-approved-one-fixed-r192-seed-extraction-only','parent-approved-supplied-r192-products-only'],required=True);a=p.parse_args()
    R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';D=Path(__file__).resolve().parent;W=a.output.resolve();assert D.is_relative_to(G) and W.is_relative_to(G) and W.name.startswith('r192-') and not W.exists(); assert (a.phase=='extract')==(a.authorization=='parent-approved-one-fixed-r192-seed-extraction-only')
    source=verify(D/'SOURCE.sha256',a.source_manifest_sha256);orig=G/'r192-original-seed-and-part-reuse-source2039-v1';verify(orig/'SOURCE.sha256',PRIOR_PIN);original=D/'FAR5OriginalTwoRowCertificateExtractV32039.cpp';assert SHA(original)==ORIGINAL_PIN and SHA(orig/'exact-sources'/original.name)==ORIGINAL_PIN
    # Pin original historic frozen result and code, not only copied summaries.
    plan=json.loads((orig/'R192-ORIGINAL-INPUT-AND-REUSE-PLAN.json').read_text());assert plan['key']==[13,21,75,192,81] and plan['prime']==1009 and plan['pass']==plan['seed']==1 and plan['original_frozen_csv_line_83']=='13,21,75,192,81,1,1'
    for z in plan['references']:
        q=(R/z['relative']).resolve();assert q.is_relative_to(R) and SHA(q)==z['sha256'] and q.stat().st_size==z['bytes']
    mon=R/'h3-dot-integration-candidates/run_monitored.py';assert SHA(mon)==MON_PIN
    lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    def gate():
        mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=3145728 and free>=DISK+RESERVE;return mem,free
    mem,free=gate();W.mkdir();(W/'RESOURCE-GATE.json').write_text(json.dumps({'phase':a.phase,'available_kib':mem,'free_bytes':free,'disk_floor_bytes':DISK,'reserved_bytes':RESERVE,'source_manifest_sha256':a.source_manifest_sha256,'raw_cap_bytes':CAP,'key':[13,21,75,192,81],'prime':1009,'seed':1,'scope':'certificate generation only' if a.phase=='extract' else 'supplied fixed-certificate product audit only, no elimination'},indent=2)+'\n')
    def run(cmd,label,timeout):
        gate();log=W/label
        with log.open('x') as f:rc=subprocess.run([sys.executable,str(mon),str(timeout),*map(str,cmd)],cwd=W,stdout=f,stderr=subprocess.STDOUT).returncode
        print(label,'exit',rc,flush=True);assert rc==0 and re.search(r'^monitored_exit=0(?:\s|$)',log.read_text(),re.M)
        return log
    try:
        if a.phase=='extract':
            assert a.input_dir is None and a.input_manifest_sha256 is None
            # No broad compile flags, no alternate key, no retry or seed search.
            binary=W/'r192-fixed-seed-v3';run(['bash','-c','ulimit -v 1048576; exec /usr/bin/g++ -std=c++17 -O2 "$1" -o "$2"','r192-compile',original,binary],'compile.log',90);assert binary.is_file() and binary.stat().st_size<2*1024*1024
            partial=W/'certificate.json.gz.partial';err=W/'extractor.stderr.log';compress=D/'stream_r192_gzip2039.py'
            stream=run(['bash','-c','set -o pipefail; ulimit -v 1048576; H3_R5_EXTRACT_APPROVED=1 "$1" r192 2>"$2" | "$3" "$4" "$5"','r192-one-fixed-seed',binary,err,sys.executable,compress,partial],'extract.log',180)
            # Only compressed bytes/JSON syntax and dimensions; independent
            # original matrix products and elimination-certificate identities
            # are the separate product-audit phase, NOT checked here.
            raw=raw_read(partial);j=json.loads(raw);assert j['key']==[13,21,75,192,81] and j['prime']==1009 and j['seed']==j['pass']==1 and len(j['Xactive'])==len(j['Yactive'])==81 and len(j['I_a'])==len(j['I_b'])==162 and len(j['arms'])==81 and len(j['dedicated'])==49
            assert [(t['n'],t['k'],t['q'],len(t['stages'])) for t in j['tests']]==[(81,49,32,49),(30,19,11,19)]
            receipt=next(json.loads(l) for l in stream.read_text().splitlines() if l.startswith('{"raw_bytes":'));assert receipt['raw_bytes']==len(raw) and receipt['raw_sha256']==hashlib.sha256(raw).hexdigest() and receipt['gzip_bytes']==partial.stat().st_size and receipt['gzip_sha256']==SHA(partial)
            cert=W/'certificate.json.gz';assert not cert.exists();partial.rename(cert);receipt.update({'key':j['key'],'prime':1009,'seed':1,'pass':1,'extractor_binary_sha256':SHA(binary),'original_source_sha256':ORIGINAL_PIN,'status':'Fixed historical r192 certificate generated; structural JSON/dimensions only. Independent supplied-product audit and formal Lean proof NOT DONE.'})
            (W/'EXTRACT-RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
        else:
            assert a.input_dir and a.input_manifest_sha256;I=a.input_dir.resolve();assert I.is_relative_to(G) and I!=W;mp=verify(I/'EXTRACT-ACCEPTED.sha256',a.input_manifest_sha256);rec=json.loads((I/'EXTRACT-RECEIPT.json').read_text());cert=I/'certificate.json.gz';assert mp[cert.name]==SHA(cert)==rec['gzip_sha256'] and cert.stat().st_size==rec['gzip_bytes'] and rec['key']==[13,21,75,192,81] and rec['prime']==1009 and rec['seed']==rec['pass']==1 and rec['original_source_sha256']==ORIGINAL_PIN
            raw=raw_read(cert);assert hashlib.sha256(raw).hexdigest()==rec['raw_sha256'] and len(raw)==rec['raw_bytes'];del raw
            checker=D/'R192IndependentSuppliedProductsGzip2039.py';log=run(['bash','-c','ulimit -v 1572864; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 H3_R5_EXTRACT_APPROVED=1; exec "$1" "$2" r192 "$3"','r192-fixed-products-only',sys.executable,checker,cert],'independent-products.log',120);t=log.read_text();assert rec['raw_sha256'] in t and 'Exact integer/product replay only; no Lean/GridSpan or true residual claimed' in t
            (W/'PRODUCT-AUDIT-RECEIPT.json').write_text(json.dumps({'scope':'actual supplied products only; no formal proof acceptance','input_dir':str(I.relative_to(R)),'input_manifest_sha256':a.input_manifest_sha256,'compressed_sha256':rec['gzip_sha256'],'raw_sha256':rec['raw_sha256'],'checker_sha256':SHA(checker)},indent=2)+'\n')
    except BaseException:
        out=W/'BLOCKED.sha256';out.write_text(''.join(f'{SHA(x)}  {x.name}\n' for x in sorted(W.iterdir()) if x.is_file() and x!=out));raise
    out=W/('EXTRACT-ACCEPTED.sha256' if a.phase=='extract' else 'PRODUCT-AUDIT-ACCEPTED.sha256');out.write_text(''.join(f'{SHA(x)}  {x.name}\n' for x in sorted(W.iterdir()) if x.is_file() and x!=out));print('Exact fixed r192 phase',a.phase,'output manifest',SHA(out),'; NOT LEAN PROOF',flush=True)
if __name__=='__main__':main()
