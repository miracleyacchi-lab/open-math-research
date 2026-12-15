#!/usr/bin/env python3
"""Source-pinned memory recovery for never-accepted blocks, preserving the
original theorem statements, names, all accepted source/module bytes,
and the pre-existing 23_23 micro/interval generator.
"""
from pathlib import Path
import hashlib
import runpy
import sys
from oom_interval_recovery import refine_oom, range_parts, NS, sha, DRIVER_SHA
from micro_weight_recovery import refine_weight, refine_layout

LABEL_TARGETS={
 '21_26':('SeedGroup3Part2_2','9f32185738353207265d97c00fb7308c1ef286d9cf17a2c19a5cb638ed6ff251',959),
 '23_23':('SeedGroup6Part2_2','025fed64c2c9980f2620232cb892ee12e872bb73d6160aa8424889bb6850d957',1044),
}
WORD_OPEN='open _root_.Friedland.Word _root_.Friedland.Word.Plane\n'

def replace_block(files,target,head,footer,pieces,prefix):
    imports,section=head.split('\nsection\n',1)
    assert all(not x or x.startswith('import ') for x in imports.splitlines())
    assert all(not x or x.startswith(('namespace ','open ','set_option ')) for x in section.splitlines())
    out={};names=[]
    for m,v in files.items():
        if m!=target:
            assert m not in out
            out[m]=v
            continue
        for i,part in enumerate(pieces):
            name=m if i==len(pieces)-1 else f'{m}{prefix}{i}'
            assert name not in out and (name==target or name not in files)
            prior='import '+names[-1]+'\n' if names else ''
            out[name]=imports.rstrip('\n')+'\n'+prior+'\nsection\n'+section+part+footer
            names.append(name)
    assert names[-1]==target and all(out[m]==v for m,v in files.items() if m!=target)
    return out,names

def refine_v2(files,chunks,case):
    # Original exact source transformations for 23_23, unchanged.
    files,chunks=refine_weight(files,chunks,case)
    files,chunks=refine_layout(files,chunks,case)
    files,chunks=refine_oom(files,chunks,case)
    if case=='22_26':
        target='SeedGroup13Part1_2OOMRange0'
        raw=files[target]
        assert sha(raw)=='b26540bbb055bb3c4bbb2bda4ee9eabf101b3a2ba0f2b4e09decdd980eef3c80'
        # Exactly the namespace opening used in the already checked 23_23 layout leaf.
        old='def layoutRangeRow (j : Fin 1084) : Prop :=\n'
        assert raw.count(old)==1 and WORD_OPEN not in raw
        files=dict(files);files[target]=raw.replace(old,WORD_OPEN+old)
        return files,{'original_chunks':chunks,'namespace_fix':target}
    if case in LABEL_TARGETS:
        target,pin,n=LABEL_TARGETS[case]
        raw=files[target];assert sha(raw)==pin
        w='W'+case
        ns='ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close'+case
        footer='end '+ns+'\nend\n'
        old=f'theorem labels : (fun z=>(idx z).1)={w}.label := by\n  have h:∀ z,(idx z).1={w}.label z:=by decide +kernel\n  exact funext h\n\n'
        assert raw.count(old)==1 and raw.endswith(footer)
        head,tail=raw.split(old,1);remaining=tail[:-len(footer)]
        assert remaining.startswith('def matchPivotRow ')
        leaves,joins,root,bounds=range_parts('labelRangeRow','labelRange',0,n,16)
        pieces=[f'def labelRangeRow (z : Fin {n}) : Prop := (idx z).1 = {w}.label z\n']+leaves+[joins+
          f'theorem labels : (fun z=>(idx z).1)={w}.label := by\n  exact funext ({NS}.close labelRangeRow (by decide) {root})\n',remaining]
        out,names=replace_block(files,target,head,footer,pieces,'OOMLabel')
        return out,{'original_chunks':chunks,'label_refinement':{'target':target,'source_sha256':pin,'ranges':bounds,'names':names}}
    if case=='23_26':
        target='SeedGroup0Part1_3'
        pin='027926d4d340a2ba07ac1c3488495794fb1fdc93c802184d2e4b9e763c2ec9e7'
        raw=files[target];assert sha(raw)==pin
        footer='end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.W23_26\nend\n'
        lead='def label (i:Fin 1250) := labels[i.val]?.getD 0'
        layout='theorem layout : masksAgree label mask := by decide +kernel\n'
        weight='theorem weightRangeFrom0Len19 : '+NS+'.holds weightRangeRow 0 19 (by decide) := by\n  unfold '+NS+'.holds weightRangeRow\n  decide +kernel\n'
        assert raw.count(lead)==raw.count(layout)==raw.count(weight)==1 and raw.endswith(weight+footer)
        head,tail=raw.split(lead,1);defs,tail=(lead+tail).split(layout,1);wdefs,tail=tail.split(weight,1)
        assert tail==footer and wdefs.startswith('def weightRangeRow (i:Fin 1250) : Prop :=\n')
        leaves,joins,root,bounds=range_parts('layoutRangeRow','layoutRange',0,1250,32)
        wleaves,wjoins,wroot,wbounds=range_parts('weightRangeRow','weightRangeOOM',0,19,4,'weightRangeFrom0Len19')
        assert wroot=='weightRangeFrom0Len19'
        pieces=[defs+WORD_OPEN+'def layoutRangeRow (j : Fin 1250) : Prop :=\n  digit (mask (label j)) j.val = B - 1\n']+leaves+[joins+
          'theorem layout : masksAgree label mask := by\n'+f'  exact {NS}.close layoutRangeRow (by decide) {root}\n'+wdefs]+wleaves+[wjoins]
        out,names=replace_block(files,target,head,footer,pieces,'OOMRange')
        return out,{'original_chunks':chunks,'layout_refinement':{'target':target,'source_sha256':pin,'layout_ranges':bounds,'weight_ranges':wbounds,'names':names}}
    return files,chunks

def main():
    here=Path(__file__).resolve().parent
    b=(here/'split_recovery_driver.py').read_bytes();assert hashlib.sha256(b).hexdigest()==DRIVER_SHA
    s=b.decode()
    anchors={
      'from split_seed_modules import split_group':'from split_seed_modules import split_group\\nfrom oom_interval_recovery_v2 import refine_v2',
      '            files,chunks=split_group(name,g.read_text(),k)':'            files,chunks=split_group(name,g.read_text(),k)\n            files,chunks=refine_v2(files,chunks,k)',
    }
    for a,b in anchors.items():assert s.count(a)==1,a;s=s.replace(a,b)
    dst=here/'_generated_oom_interval_driver_v2.py';compile(s,str(dst),'exec');assert not dst.exists()
    dst.write_text(s)
    try:
        sys.argv[0]=str(dst);runpy.run_path(str(dst),run_name='__main__')
    finally:dst.unlink(missing_ok=True)
if __name__=='__main__':
    assert __debug__;main()
