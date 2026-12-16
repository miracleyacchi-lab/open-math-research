#!/usr/bin/env python3
"""Only refine source-pinned, unaccepted OOM blocks; preserve accepted source bytes.
Reuse v3's transformations, not its broken driver-string injection."""
from pathlib import Path
import hashlib, re, runpy, sys
from oom_interval_recovery_v3 import refine_v3, replace_block, range_parts, NS, sha, DRIVER_SHA
LABELS={
 '22_26':('SeedGroup13Part2_2','99f45c63adcd6d5be18ceee7cfa27a7e7d1ba668d8787cf96fc13a7f0d8c9c54',1084),
 '23_26':('SeedGroup0Part2_2','a02e83281128bf12284f0178681823d4f91ab19554fcdd28608ff3a5c34dbd6c',1250),
}
RESIDUALS={
 '21_23':('SeedGroup1Part2_17','61772e775432bc53c9e2e38bcaf89168fc46e61dad6c19c85ccab20e8d427271',14,11),
 '23_23':('SeedGroup6Part2_24','182c71794532839e6ee0d760185c1e5a1ed52a8fd97d8dafa9c97b7c5ec9dbd2',0,4),
}
def refine_new_v4(files,case):
    if case in LABELS:
        target,pin,n=LABELS[case];raw=files[target];assert sha(raw)==pin
        w='W'+case
        footer=f'end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close{case}\nend\n'
        old=f'theorem labels : (fun z=>(idx z).1)={w}.label := by\n  have h:∀ z,(idx z).1={w}.label z:=by decide +kernel\n  exact funext h\n\n'
        assert raw.count(old)==1 and raw.endswith(footer)
        head,tail=raw.split(old,1);remaining=tail[:-len(footer)]
        assert remaining.startswith('def matchPivotRow ')
        leaves,joins,root,bounds=range_parts('labelRangeRow','labelRange',0,n,16)
        pieces=[f'def labelRangeRow (z : Fin {n}) : Prop := (idx z).1 = {w}.label z\n']+leaves+[joins+
          f'theorem labels : (fun z=>(idx z).1)={w}.label := by\n  exact funext ({NS}.close labelRangeRow (by decide) {root})\n',remaining]
        meta={'ranges':bounds}
    elif case in RESIDUALS:
        target,pin,start,count=RESIDUALS[case];raw=files[target];assert sha(raw)==pin
        footer=f'end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close{case}\nend\n'
        assert raw.endswith(footer)
        head,body=raw.split('theorem ',1)
        parts=re.split(r'(?=^theorem )','theorem '+body[:-len(footer)],flags=re.M)[1:]
        pieces=[];intervals=[]
        for part in parts:
            m=re.fullmatch(r'theorem (matchResidualFrom\d+Len\d+) : '+re.escape(NS)+r'\.holds matchResidualRow (\d+) (\d+) \(by decide\) := by\n  unfold '+re.escape(NS)+r'\.holds matchResidualRow\n  decide \+kernel\n',part)
            if not m:
                assert f'{NS}.join ' in part or f'{NS}.close ' in part
                pieces.append(part);continue
            name,s,n=m.groups();s=int(s);n=int(n)
            leaves,joins,root,bounds=range_parts('matchResidualRow','matchResidualOOM',s,n,1,name)
            assert root==name;pieces+=leaves+([joins] if joins else []);intervals+=bounds
        assert intervals==[(i,1) for i in range(start,start+count)]
        meta={'ranges':intervals}
    else:return files,{}
    out,names=replace_block(files,target,head,footer,pieces,'OOMV4')
    return out,{'target':target,'source_sha256':pin,'names':names,**meta}
def refine_v4(files,chunks,case):
    files,chunks=refine_v3(files,chunks,case)
    out,meta=refine_new_v4(files,case)
    return out,{'original_chunks':chunks,'v4':meta}
def main():
    here=Path(__file__).resolve().parent
    b=(here/'split_recovery_driver.py').read_bytes();assert hashlib.sha256(b).hexdigest()==DRIVER_SHA
    s=b.decode()
    anchors={
      'from split_seed_modules import split_group':'from split_seed_modules import split_group\\nfrom oom_interval_recovery_v4 import refine_v4',
      '            files,chunks=split_group(name,g.read_text(),k)':'            files,chunks=split_group(name,g.read_text(),k)\n            files,chunks=refine_v4(files,chunks,k)',
    }
    for a,b in anchors.items():assert s.count(a)==1,a;s=s.replace(a,b)
    dst=here/'_generated_oom_interval_driver_v4.py';compile(s,str(dst),'exec');assert not dst.exists()
    dst.write_text(s)
    try:
        sys.argv[0]=str(dst);runpy.run_path(str(dst),run_name='__main__')
    finally:dst.unlink(missing_ok=True)
if __name__=='__main__':
    assert __debug__;main()
