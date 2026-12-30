#!/usr/bin/env python3
"""SOURCE ONLY exact source pruning for dedicated-only owners of original
r207 two periods. No rank/data calculation or proof body change for
any remaining actual physical/mixed row theorem. Do not run until parent."""
from pathlib import Path
from hashlib import sha256
import json,re,os,argparse

def h(p):return sha256(Path(p).read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser();p.add_argument('packed',type=Path);p.add_argument('original',type=Path);p.add_argument('fresh',type=Path);a=p.parse_args()
    if os.environ.get('H3_R207_DEDICATED_SOURCE_APPROVED')!='1':raise SystemExit('explicit parent source-only approval required')
    M=a.packed/'manifest.json';assert h(M)=='6b1c9d2e1717893ed25e90d7b4f2e5da016ca14314fa3d3f2a66d204fa32d026'
    D=json.loads(M.read_text());assert D['key']==[13,21,100,207,66]
    # Compute just literal role intervals, not products or a rank test.
    shared=set();dedicated=set()
    for T in D['tests']:
        k,q=T['k'],T['q'];dedicated.update(range(k));shared.update(range(k,k+q))
    only=sorted(dedicated-shared);assert only==list(range(5))+list(range(9,17))
    S=a.original/'source_manifest.json';assert h(S)=='623760143839f364004b05ee0027c767a9ffcdb2a6bef705190ffd564ac6e442'
    SM=json.loads(S.read_text());a.fresh.mkdir(exist_ok=False)
    out={}
    for i in only:
        N=f'Owner{i:03d}';n=f'R5ActualR207{N}2039.lean';src=a.original/n
        s=SM['modules'][n];assert h(src)==s
        lines=src.read_text().splitlines(True)
        drop={N+x for x in ['Split','Split_ok','Sp','KPack','Kernel','Inv','Reduced','ReducedRight','RREF','Pivot','KernelPivot','KernelFree']}
        keep=[];removed=[];found=set();removing=False;oldimp=f'import R5Packedr207_owner{i:03d}RREF2039\n'
        for line in lines:
            if line==oldimp:removed.append(line);continue
            m=re.match(r'^(def|theorem) (\w+)',line)
            if m:
                name=m.group(2);removing=name in drop
                if removing:found.add(name)
            elif line.startswith('#print axioms ') or line.startswith('end'):
                removing=False
            if line.startswith('#print axioms ') and line.strip().split()[-1] in drop:removed.append(line);continue
            (removed if removing else keep).append(line)
        assert found==drop and oldimp in removed
        new=''.join(keep)
        for suf in ['Selection','Physical','PhysicalRead','WRead','Projected','Mix','PaperA','MixRight','Mixed']:
            assert re.search(r'^(def|theorem) '+N+suf+r'\b',new,re.M)
        assert 'R5Packedr207_owner'+f'{i:03d}'+'RREF2039' not in new
        dst=a.fresh/n;dst.write_text(new)
        out[n]={'oldSHA':s,'newSHA':h(dst),'removedNames':sorted(found),'removedImport':oldimp.strip()}
    (a.fresh/'manifest.json').write_text(json.dumps({'status':'SOURCE ONLY exact prune unused dedicated-only shared RREF proof obligations; retained definition/proof lines byte-identical. Both periods exact. Other owners unchanged. No rank/Lean.','sourceManifestSHA':h(S),'dataManifestSHA':h(M),'dedicatedOnly':only,'modules':out},indent=2)+'\n')
if __name__=='__main__':main()
