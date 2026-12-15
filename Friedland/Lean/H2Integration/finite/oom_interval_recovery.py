#!/usr/bin/env python3
"""Only refine the two source-pinned, never-accepted OOM targets.
Retain all original theorem statements and all preceding accepted modules.
The generated proof uses FinIntervals.holds/join/close and Lean kernel decide,
not an external oracle. Keep the former module names for downstream imports.
"""
from pathlib import Path
import hashlib
import runpy
import sys
from pivot_21_23_isolated_recovery import refine_isolated, DRIVER_SHA

NS='_root_.Friedland.FinIntervals'
TARGETS={
 '21_23':('SeedGroup1Part2_2Isolated0','a4e2c84a4364073de1d2f322be3e903ac692efc3f4a567601afad26f3891054e',
          'ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close21_23'),
 '22_26':('SeedGroup13Part1_2','153fe69947d903b4776e673d65801d661de50b3e96f62063bfae30db98ec0bc2',
          'ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.W22_26'),
}
def sha(s):return hashlib.sha256(s.encode()).hexdigest()

def range_parts(P,prefix,start,n,limit,root_name=None):
    assert start>=0 and n>0 and limit>0
    bounds=[(s,min(limit,start+n-s)) for s in range(start,start+n,limit)]
    leaves=[];joins=[]
    def go(lo,hi):
        s=bounds[lo][0]
        k=sum(c for _,c in bounds[lo:hi])
        label=(root_name if lo==0 and hi==len(bounds) and root_name else f'{prefix}From{s}Len{k}')
        lhs=f'theorem {label} : {NS}.holds {P} {s} {k} (by decide) := '
        if hi-lo==1:
            leaves.append((s,k,label,lhs+f'by\n  unfold {NS}.holds {P}\n  decide +kernel\n'))
        else:
            mid=(lo+hi)//2
            a,b=go(lo,mid),go(mid,hi)
            l=bounds[mid][0]-s
            joins.append(lhs+f'{NS}.join {P} {s} {l} {k-l} (by decide) {a} {b}\n')
        return label
    root=go(0,len(bounds))
    assert [i for s,k,_,_ in leaves for i in range(s,s+k)]==list(range(start,start+n))
    assert len(joins)==len(leaves)-1
    return [p for _,_,_,p in leaves],''.join(joins),root,bounds

def refine_oom(files,chunks,case):
    files,chunks=refine_isolated(files,chunks,case)
    if case not in TARGETS:return files,chunks
    target,pin,namespace=TARGETS[case]
    raw=files[target]
    assert sha(raw)==pin, 'unrecognized OOM target: '+target
    footer='end '+namespace+'\nend\n'
    assert raw.endswith(footer)
    if case=='21_23':
        old='theorem labels : (fun z=>(idx z).1)=W21_23.label := by\n  have h:∀ z,(idx z).1=W21_23.label z:=by decide +kernel\n  exact funext h\n\n'
        assert raw.count(old)==1 and raw.endswith(old+footer)
        head=raw[:-len(old+footer)]
        leaves,joins,root,bounds=range_parts('labelRangeRow','labelRange',0,930,16)
        pieces=['def labelRangeRow (z : Fin 930) : Prop := (idx z).1 = W21_23.label z\n']+leaves+[joins+
            'theorem labels : (fun z=>(idx z).1)=W21_23.label := by\n'+
            f'  exact funext ({NS}.close labelRangeRow (by decide) {root})\n']
        meta={'label_ranges':bounds,'domain':930}
    else:
        lead='def label (i:Fin 1084) := labels[i.val]?.getD 0'
        layout='theorem layout : masksAgree label mask := by decide +kernel\n'
        weight='theorem weightRangeFrom0Len16 : '+NS+'.holds weightRangeRow 0 16 (by decide) := by\n  unfold '+NS+'.holds weightRangeRow\n  decide +kernel\n'
        assert raw.count(lead)==raw.count(layout)==raw.count(weight)==1 and raw.endswith(weight+footer)
        head,tail=raw.split(lead,1)
        defs,tail=(lead+tail).split(layout,1)
        wdefs,tail=tail.split(weight,1)
        assert tail==footer and wdefs.startswith('def weightRangeRow (i:Fin 1084) : Prop :=\n')
        leaves,joins,root,bounds=range_parts('layoutRangeRow','layoutRange',0,1084,32)
        wleaves,wjoins,wroot,wbounds=range_parts('weightRangeRow','weightRangeOOM',0,16,4,'weightRangeFrom0Len16')
        assert wroot=='weightRangeFrom0Len16'
        pieces=[defs+'def layoutRangeRow (j : Fin 1084) : Prop :=\n  digit (mask (label j)) j.val = B - 1\n']+leaves+[joins+
            'theorem layout : masksAgree label mask := by\n'+
            f'  exact {NS}.close layoutRangeRow (by decide) {root}\n'+wdefs]+wleaves+[wjoins]
        meta={'layout_ranges':bounds,'weight_ranges':wbounds,'domain':1084}
    imports,section=head.split('\nsection\n',1)
    assert all(not x or x.startswith('import ') for x in imports.splitlines())
    assert all(not x or x.startswith(('namespace ','open ','set_option ')) for x in section.splitlines())
    out={};names=[]
    for m,v in files.items():
        if m!=target:
            assert m not in out
            out[m]=v
            continue
        for i,p in enumerate(pieces):
            name=m if i==len(pieces)-1 else f'{m}OOMRange{i}'
            assert name not in out and (name==target or name not in files)
            prior='import '+names[-1]+'\n' if names else ''
            out[name]=imports.rstrip('\n')+'\n'+prior+'\nsection\n'+section+p+footer
            names.append(name)
    assert names[-1]==target
    assert all(out[m]==v for m,v in files.items() if m!=target)
    return out,{'original_chunks':chunks,'oom_refinement':dict(meta,target=target,sha256=pin,names=names)}

def main():
    here=Path(__file__).resolve().parent
    b=(here/'split_recovery_driver.py').read_bytes()
    assert hashlib.sha256(b).hexdigest()==DRIVER_SHA
    s=b.decode()
    anchors={
      'from split_seed_modules import split_group':'from split_seed_modules import split_group\\nfrom oom_interval_recovery import refine_oom',
      '            files,chunks=split_group(name,g.read_text(),k)':'            files,chunks=split_group(name,g.read_text(),k)\n            files,chunks=refine_oom(files,chunks,k)',
    }
    for a,b in anchors.items():
        assert s.count(a)==1,a
        s=s.replace(a,b)
    dst=here/'_generated_oom_interval_driver.py'
    compile(s,str(dst),'exec')
    assert not dst.exists()
    dst.write_text(s)
    try:
        sys.argv[0]=str(dst)
        runpy.run_path(str(dst),run_name='__main__')
    finally:
        dst.unlink(missing_ok=True)
if __name__=='__main__':
    assert __debug__
    main()
