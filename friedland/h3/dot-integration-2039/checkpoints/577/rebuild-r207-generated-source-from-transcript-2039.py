#!/usr/bin/env python3
"""Reconstruct precisely the archived generated source/data from supplied
immutable already recovered P4 r207 transcript, NO rank/elimination/Lean."""
from pathlib import Path
from hashlib import sha256
import argparse,subprocess,os,sys,shutil

RAW='254c4f5b07fc1c9428cb92803173ea3a7540baa343e57e384130fec2f6c6688c'
SCRIPTS={
'FAR5PackedCertificateDataSourceV72039.py':'2adc00e38c3b8e4508e79a5f07d9939efb3fde8f5553e3107701136ca917ce66',
'FAR5OriginalTwoRowIndependentReplayV22039.py':'c51a688fc68b0a24f5eb4c350638b5328f850eeab3efd559a26fd18055831f2a',
'FAR5ActualLiteralAssemblySourceV22039.py':'69270506a9f5bd0516f348d3bee9535431ad93e0fdb51f51bc278ce97ce00a3c',
'FAR5ActualLiteralPeriodsSourceV22039.py':'4691a2ae04f1012e5bd4b09dfef0050445378d76db4efe0c2e6fddf46ae9cdca'}
NAMES=['R5-r207-PackedDataSourceV7-2039','R5-r207-PhysicalReadsSource-2039','R5-r207-PeriodsSource-2039']
def h(p):return sha256(p.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument('certificate',type=Path);p.add_argument('fresh',type=Path);a=p.parse_args()
    B=Path(__file__).resolve().parent
    if h(a.certificate)!=RAW:raise ValueError('exact recovered r207 raw certificate SHA required')
    for n,s in SCRIPTS.items():
        if h(B/n)!=s:raise ValueError('generator SHA mismatch '+n)
    a.fresh.mkdir(exist_ok=False)
    env=dict(os.environ,H3_R5_EXTRACT_APPROVED='1',H3_R207_ASSEMBLY_SOURCE_APPROVED='1',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
    out=[a.fresh/n for n in NAMES]
    def run(s,*t):subprocess.run([sys.executable,str(B/s),*[str(x) for x in t]],check=True,env=env)
    run('FAR5PackedCertificateDataSourceV72039.py','r207',a.certificate,out[0])
    run('FAR5ActualLiteralAssemblySourceV22039.py',out[0],out[1])
    run('FAR5ActualLiteralPeriodsSourceV22039.py',out[0],out[2])
    for name,d in zip(NAMES,out):
        sums=(B/name/'SHA256SUMS').read_text()
        expected={}
        for line in sums.splitlines():
            s,n=line.split('  ',1);expected[n]=s
        if set(x.name for x in d.iterdir())!=set(expected):raise ValueError('generated member set mismatch '+name)
        for n,s in expected.items():
            if h(d/n)!=s:raise ValueError('generated digest mismatch '+name+'/'+n)
        (d/'SHA256SUMS').write_text(sums)
    print('Reconstructed exact all 3 generated directories from raw transcript; source-only.')
if __name__=='__main__':main()
