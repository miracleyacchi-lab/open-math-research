"""Emit witnesses for the original three grid minors. The inverse is untrusted.
Each chunk proves statements about the actual minor from the Lean input.
"""
from pathlib import Path
from grid_replay import verify
from row_proof import quick_row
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
    # Large literals in one Array can exceed the memory of a Lean worker.
    # Separate declarations leave each chunk's elaboration state collectible.
    if n <= 441:
        code+='def packed : Array ℕ := #[\n'+',\n'.join(lines)+']\n'
    else:
        names=[]
        for k in range(0,n,16):
            name='part'+str(k)
            names.append(name)
            code+=f'def {name} : Array ℕ := #[\n'+',\n'.join(lines[k:k+16])+']\n'
        code+='def packed : Array ℕ := '+ ' ++ '.join(names)+'\n'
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
    # Reuse the identical formulas with minimal imports. The final
    # DirectTransfer.surjective requires them to agree definitionally.
    data=(work/f'Data{d}.lean').read_text()
    (work/f'MiniData{d}.lean').write_text(data.replace('import DirectTransfer','import MiniBase')
        .replace('open Matrix DistinguishedGrid','open Matrix MiniCell'))
    for k in range(chunks):
        row=(work/f'Row{d}B{k}.lean').read_text()
        (work/f'MiniRow{d}B{k}.lean').write_text(row.replace('import Data','import MiniData')
            .replace('DirectTransfer.check','MiniCell.check'))
    mini=('import DirectTransfer\n'+proof.replace(
        'import Data','import MiniData').replace('import Row','import MiniRow')
        .replace('DirectTransfer.check','MiniCell.check'))
    for k in range(chunks):
        if d==7 and k==0:continue
        (work/f'Quick{d}B{k}.lean').write_text(quick_row(d,k,packet))
        mini=mini.replace(f'import MiniRow{d}B{k}\n',f'import Quick{d}B{k}\n')
    (work/f'MiniWitness{d}.lean').write_text(mini)
    print('Packets',chunks,'for',d,flush=True)
if __name__=='__main__':
    import sys
    work=Path(sys.argv[1])
    if not __debug__:raise RuntimeError('Assertions required')
    for d,g in [(7,31),(9,49),(11,71)]:
        if len(sys.argv)==2 or str(d) in sys.argv[2:]:emit(work,d,g)
