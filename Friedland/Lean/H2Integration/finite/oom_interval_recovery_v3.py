#!/usr/bin/env python3
"""Targeted source-pinned refinement of four never-accepted blocks."""
from pathlib import Path
import hashlib,re,runpy,sys
from oom_interval_recovery_v2 import refine_v2,replace_block,range_parts,WORD_OPEN,NS,sha,DRIVER_SHA
LABELS={
 '20_34':('SeedGroup15Part2_2','eceb9d3b075414a9124c987636ebd5bc149587876be66101c3f5f0f9361a25da',974),
 '22_25':('SeedGroup4Part2_2','34b79b89315af4c5c578c4ac085f1c18364587f816920d438c16c57d607e447b',984),
}
def refine_new(files,case):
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
    elif case=='23_24':
        target='SeedGroup2Part1_2';pin='fe6d8e83b08a713b657633135721a8d5ad30fce78dd8f83ae41c7b5316bb5550'
        raw=files[target];assert sha(raw)==pin
        footer='end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.W23_24\nend\n'
        lead='def label (i:Fin 1176) := labels[i.val]?.getD 0'
        layout='theorem layout : masksAgree label mask := by decide +kernel\n'
        weight=f'theorem weightRangeFrom0Len18 : {NS}.holds weightRangeRow 0 18 (by decide) := by\n  unfold {NS}.holds weightRangeRow\n  decide +kernel\n'
        assert raw.count(lead)==raw.count(layout)==raw.count(weight)==1 and raw.endswith(weight+footer)
        head,tail=raw.split(lead,1);defs,tail=(lead+tail).split(layout,1);wdefs,tail=tail.split(weight,1)
        assert tail==footer and wdefs.startswith('def weightRangeRow (i:Fin 1176) : Prop :=\n')
        leaves,joins,root,bounds=range_parts('layoutRangeRow','layoutRange',0,1176,32)
        wleaves,wjoins,wroot,wbounds=range_parts('weightRangeRow','weightRangeOOM',0,18,4,'weightRangeFrom0Len18')
        assert wroot=='weightRangeFrom0Len18'
        pieces=[defs+WORD_OPEN+'def layoutRangeRow (j : Fin 1176) : Prop :=\n  digit (mask (label j)) j.val = B - 1\n']+leaves+[joins+
          f'theorem layout : masksAgree label mask := by\n  exact {NS}.close layoutRangeRow (by decide) {root}\n'+wdefs]+wleaves+[wjoins]
        meta={'layout_ranges':bounds,'weight_ranges':wbounds}
    elif case=='21_26':
        target='SeedGroup3Part2_13';pin='a5b71cefbb2da028276ef6edc7fb4e4c5eda4c6d3a6c856e422145a692e1ad8c'
        raw=files[target];assert sha(raw)==pin
        footer='end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close21_26\nend\n'
        head,body=raw.split('def matchResidualRow ',1);assert body.endswith(footer)
        parts=re.split(r'(?=^theorem )','def matchResidualRow '+body[:-len(footer)],flags=re.M)
        assert len(parts)==8
        pieces=[parts[0]];intervals=[]
        for part in parts[1:]:
            m=re.fullmatch(r'theorem (matchResidualFrom\d+Len\d+) : '+re.escape(NS)+r'\.holds matchResidualRow (\d+) (\d+) \(by decide\) := by\n  unfold '+re.escape(NS)+r'\.holds matchResidualRow\n  decide \+kernel\n',part)
            if not m:
                assert f'{NS}.join matchResidualRow' in part
                pieces.append(part);continue
            name,s,n=m.groups();s=int(s);n=int(n)
            leaves,joins,root,bounds=range_parts('matchResidualRow','matchResidualOOM',s,n,1,name)
            assert root==name;pieces+=leaves+[joins];intervals+=bounds
        assert intervals==[(i,1) for i in range(13)]
        meta={'ranges':intervals}
    else:return files,{}
    out,names=replace_block(files,target,head,footer,pieces,'OOMV3')
    return out,{'target':target,'source_sha256':pin,'names':names,**meta}
def refine_v3(files,chunks,case):
    files,chunks=refine_v2(files,chunks,case)
    out,meta=refine_new(files,case)
    return out,{'original_chunks':chunks,'v3':meta}
def main():
    here=Path(__file__).resolve().parent
    b=(here/'split_recovery_driver.py').read_bytes();assert hashlib.sha256(b).hexdigest()==DRIVER_SHA
    s=b.decode()
    anchors={
      'from split_seed_modules import split_group':'from split_seed_modules import split_group\nfrom oom_interval_recovery_v3 import refine_v3',
      '            files,chunks=split_group(name,g.read_text(),k)':'            files,chunks=split_group(name,g.read_text(),k)\n            files,chunks=refine_v3(files,chunks,k)',
    }
    for a,b in anchors.items():assert s.count(a)==1,a;s=s.replace(a,b)
    dst=here/'_generated_oom_interval_driver_v3.py';compile(s,str(dst),'exec');assert not dst.exists()
    dst.write_text(s)
    try:
        sys.argv[0]=str(dst);runpy.run_path(str(dst),run_name='__main__')
    finally:dst.unlink(missing_ok=True)
if __name__=='__main__':
    assert __debug__;main()
