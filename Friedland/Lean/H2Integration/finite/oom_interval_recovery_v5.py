#!/usr/bin/env python3
"""Residual proof recovery restricted to exact never-accepted source hashes.

Keep all v4 source transformations. For the two cases where a single residual
row already exhausts memory, split each row over its original finite z domain.
The proof is assembled by FinIntervals.join/close and finite-index equality.
"""
from pathlib import Path
import hashlib,re,runpy,sys
from oom_interval_recovery_v4 import refine_v4,replace_block,range_parts,NS,sha,DRIVER_SHA

# Four failed blocks and the three immediately following unaccepted singleton
# leaves of the same 23_23 block. No successful module is in this list.
TARGETS={
 '20_34':{'SeedGroup15Part2_10':'2c2ac6d1cd047f1b95fa87d95eeec300b74137ee08559917357ad8401d26a7b1'},
 '21_23':{'SeedGroup1Part2_18':'be8f351a853fdb8ed4c20a7cd5d752ae25510e7d0ee21d7a5cb50568f4a63f1b'},
 '22_26':{'SeedGroup13Part2_18':'8bd85234e600a15f1394d30fe9c5fcadacd14926400ad40988d856b93e7d8b71'},
 '23_23':{
  'SeedGroup6Part2_24OOMV44':'b50e71cda382cce337233be3b3474f8331ebfa97f298bee84dbe1f50f87b4547',
  'SeedGroup6Part2_24OOMV45':'6280d0cdd84abc99ca590958ec88484f238395db878ab7778dac3ec8b8ccc93e',
  'SeedGroup6Part2_24OOMV47':'24844c63add6560cb273c5e0794b49182713eec496324bbb90d840afa8c57604',
  'SeedGroup6Part2_24OOMV48':'888beb3e54f8f5c1e486618057c5d32dc0b3a2dc242159620eab4c636f463c49',
 },
}
COLS={'22_26':('SeedGroup13Part2_18',124,1084),
      '23_23':('SeedGroup6Part2_24OOMV43',153,1044)}
DIRECT=re.compile(r'^theorem (matchResidual(?:OOM)?From\d+Len\d+) : '+re.escape(NS)+
 r'\.holds matchResidualRow (\d+) (\d+) \(by decide\) := by\n  unfold '+
 re.escape(NS)+r'\.holds matchResidualRow\n  decide \+kernel\n',re.M)

def get_cell_body(files,case):
    module,n,m=COLS[case]
    src=files[module]
    marker=f'def matchResidualRow (i:Fin {n}) : Prop :=\n  ∀ (t:Fin 1) (z:Fin {m}), '
    assert src.count(marker)==1
    tail=src.split(marker,1)[1];body=re.split(r'(?m)^(theorem |end )',tail,maxsplit=1)[0]
    expect=f'''let l:=(idx z).1
    (entry ((W{case}.R t)[i.val]?.getD 0) z.val +
       entry ((blocky t l)[i.val]?.getD 0) (idx z).2.val)%1009 =
      entry ((dS t)[i.val]?.getD 0) (crCode (l,dU l (idx z).2)).val
'''
    assert body==expect
    return n,m,body

def column_row(row,n,m,body,outer_name):
    pred=f'residualCellV5R{row}'
    defs=f'def {pred} (z : Fin {m}) : Prop :=\n  let i : Fin {n} := ⟨{row}, by decide⟩\n  ∀ (t : Fin 1), '+body
    leaves,joins,root,bounds=range_parts(pred,f'{pred}Range',0,m,128)
    theorem=f'''theorem {outer_name} : {NS}.holds matchResidualRow {row} 1 (by decide) := by
  have hrow : matchResidualRow ⟨{row}, by decide⟩ := by
    intro t z
    exact ({NS}.close {pred} (by decide) {root} z) t
  unfold {NS}.holds
  intro j
  have hj : j.val = 0 := by omega
  have hi : (⟨{row}+j.val, by omega⟩ : Fin {n}) = ⟨{row}, by decide⟩ :=
    Fin.ext (by simp [hj])
  exact hi.symm ▸ hrow
'''
    return [defs]+leaves+[joins+theorem],bounds

def refine_new_v5(files,case):
    targets=TARGETS.get(case,{})
    if not targets:return files,{}
    cols=get_cell_body(files,case) if case in COLS else None
    result={};out=files
    for target,pin in targets.items():
        raw=out[target];assert sha(raw)==pin
        footer=f'end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close{case}\nend\n'
        assert raw.endswith(footer)
        head,body=raw.split('theorem ',1);body='theorem '+body[:-len(footer)]
        pieces=[];pos=0;ranges=[];col_bounds={}
        for h in DIRECT.finditer(body):
            if h.start()>pos:pieces.append(body[pos:h.start()])
            name,s,n=h.groups();s,n=int(s),int(n)
            leaves,joins,root,bounds=range_parts('matchResidualRow','matchResidualV5',s,n,1,name)
            assert root==name
            ranges.extend(bounds)
            if cols:
                for (row,count),leaf in zip(bounds,leaves,strict=True):
                    assert count==1
                    outer_name=re.match(r'theorem (\w+)',leaf).group(1)
                    new,b=column_row(row,*cols,outer_name)
                    pieces+=new;col_bounds[row]=b
            else:pieces+=leaves
            if joins:pieces.append(joins)
            pos=h.end()
        assert ranges, target
        if pos<len(body):pieces.append(body[pos:])
        out,names=replace_block(out,target,head,footer,pieces,'OOMV5')
        result[target]={'source_sha256':pin,'names':names,'row_ranges':ranges,'column_ranges':col_bounds}
    assert all(out[m]==s for m,s in files.items() if m not in targets)
    return out,result

def refine_v5(files,chunks,case):
    files,chunks=refine_v4(files,chunks,case)
    out,meta=refine_new_v5(files,case)
    return out,{'original_chunks':chunks,'v5':meta}
def main():
    here=Path(__file__).resolve().parent
    b=(here/'split_recovery_driver.py').read_bytes();assert hashlib.sha256(b).hexdigest()==DRIVER_SHA
    s=b.decode()
    anchors={
      'from split_seed_modules import split_group':'from split_seed_modules import split_group\\nfrom oom_interval_recovery_v5 import refine_v5',
      '            files,chunks=split_group(name,g.read_text(),k)':'            files,chunks=split_group(name,g.read_text(),k)\n            files,chunks=refine_v5(files,chunks,k)',
    }
    for a,b in anchors.items():assert s.count(a)==1,a;s=s.replace(a,b)
    dst=here/'_generated_oom_interval_driver_v5.py';compile(s,str(dst),'exec');assert not dst.exists()
    dst.write_text(s)
    try:
        sys.argv[0]=str(dst);runpy.run_path(str(dst),run_name='__main__')
    finally:dst.unlink(missing_ok=True)
if __name__=='__main__':
    assert __debug__;main()
