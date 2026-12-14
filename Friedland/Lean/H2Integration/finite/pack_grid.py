"""Emit witnesses for the original three grid minors. The inverse is untrusted.
Each chunk proves statements about the actual minor from the Lean input.
"""
from pathlib import Path
from grid_replay import verify
import math
def emit(work,d,g,packet=8):
    n=(d+2)*d*d
    base=Path(__file__).resolve().parents[1]
    X=verify(d,g)
    assert X.shape==(n,n)
    words=[sum(int(x)<<(39*j) for j,x in enumerate(row)) for row in X]
    lines=[hex(w) for w in words]
    src=(base/'combined'/f'Grid{d}.lean').read_text()
    pos=src.index('set_option maxRecDepth',src.index('def minor'))
    rest=src.index('end ResearchVerification.',pos)
    code=src[:pos].replace('import GridBase','import DirectTransfer')
    chunks=math.ceil(n/packet)
    code+='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    code+='def packed : Array ℕ := #[\n'+',\n'.join(lines)+']\n'
    code+=f'''def candidate (i : Fin {n}) := packed[i.val]?.getD 0
def address (b : Fin {chunks}) (j : Fin {packet}) : Fin {n} :=
  ⟨(b.val*{packet}+j.val)%{n},Nat.mod_lt _ (by decide)⟩
theorem covers (i : Fin {n}) : ∃ b j, address b j=i := by
  refine ⟨⟨i.val/{packet},by omega⟩,⟨i.val%{packet},by omega⟩,Fin.ext ?_⟩
  simp only [address]
  omega
'''
    (work/f'Data{d}.lean').write_text(code+src[rest:src.index('section',rest)])
    ns=f'ResearchVerification.Friedland.SquareH2.GridAnchor{d}'
    proof='import Data'+str(d)+'\n'
    cases=[]
    for k in range(chunks):
        name=f'Row{d}B{k}'
        proof+='import '+name+'\n'
        (work/(name+'.lean')).write_text(f"""import Data{d}
namespace {ns}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem packet{k} : ∀ j, DirectTransfer.check minor candidate (address {k} j)=true := by
  decide +kernel
#print axioms packet{k}
end {ns}
""")
        cases.append(f'    · exact packet{k}\n')
    proof+=f'''namespace {ns}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem checked : ∀ i, DirectTransfer.check minor candidate i=true := by
  have h : ∀ b j, DirectTransfer.check minor candidate (address b j)=true := by
    intro b
    fin_cases b
'''+''.join(cases)+'''  intro i
  obtain ⟨b,j,rfl⟩ := covers i
  exact h b j
'''
    proof+=src[rest:].replace('TransposeMinor1009.surjective','DirectTransfer.surjective').replace(')) checked', ')) (by decide) candidate checked')
    proof=proof.replace('end '+ns+'\n\nend\n\nsection','end '+ns+'\n\nsection',1)
    (work/f'Witness{d}.lean').write_text(proof)
    print('Packets',chunks,'for',d,flush=True)
if __name__=='__main__':
    import sys
    work=Path(sys.argv[1])
    if not __debug__:raise RuntimeError('Assertions required')
    for d,g in [(7,31),(9,49),(11,71)]:
        if len(sys.argv)==2 or str(d) in sys.argv[2:]:emit(work,d,g)
