"""Move the original minor inverse to all cell columns, retaining the given factors.
Lean checks each nonzero contribution using Sparsity of the cell, including the two
unused columns through a zero inverse row. This script is not a proof oracle."""
from pathlib import Path
import re,sys,math
import numpy as np
from grid_replay import verify

def emit(work,d,g,step=8):
    n=(d+2)*d*d
    a=d+2
    src=Path(__file__).resolve().parents[1]/'combined'/f'Grid{d}.lean'
    text=src.read_text()
    def array(name):
        block=re.search('def '+name+r' : Array [^\n]*? := #\[(.*?)\]',text,re.S)
        if not block:raise ValueError(name)
        return [int(x) for x in block.group(1).split(',')]
    sel,back=map(array,('selected','rowInverse'))
    X=verify(d,g)
    W=[0]*(n+2)
    for k,r in zip(sel,X):
        W[k]=sum(int(r[j])<<(39*l) for l,j in enumerate(back))
    ns=f'ResearchVerification.Friedland.SquareH2.SparseCell{d}'
    head=f'''namespace {ns}
open _root_.Friedland.Word.Multiplication.Sparse
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
    code='import CellSparse\n'+head
    for name,stride in [('xr',a),('xc',a),('y',d),('z',d)]:
        vec=array(name+'Data')
        assert all(0<=x<=1023 for x in vec)
        p=sum(v<<(10*j) for j,v in enumerate(vec))
        code+=f'def {name} (t i : ℕ) : ℕ := ({hex(p)} >>> (10*(t*{stride}+i))) % 1024\n'
    def tree(lo,hi):
        if lo+1==hi:return hex(W[lo])
        mid=(lo+hi)//2
        return f'(if i < {mid} then {tree(lo,mid)} else {tree(mid,hi)})'
    for l in range(0,len(W),16):
        code+=f'def block{l} (i : ℕ) : ℕ := {tree(l,min(len(W),l+16))}\n'
    def byblock(lo,hi):
        if lo+1==hi:return f'block{lo*16} i'
        m=(lo+hi)//2
        return f'(if i < {m*16} then {byblock(lo,m)} else {byblock(m,hi)})'
    code+=f'''def value (i : ℕ) : ℕ := {byblock(0,math.ceil(len(W)/16))}
def data : Data := ⟨xr,xc,y,z,value,(fun t j => value ({a}+t*{d}+j)),
  fun t k => value ({a+g*d}+t*{d}+k)⟩
def address (r : ℕ) : Bool := valid data {n} 0 {g} (r/{d*d}) (r/{d}%{d}) (r%{d}) r
end {ns}
'''
    (work/f'SparseData{d}.lean').write_text(code)
    checks=f'import SparseData{d}\n'+head
    blocks=math.ceil(n/step)
    for b in range(blocks):
        checks+=f'theorem part{b} : ∀ j : Fin {step},address (({b}*{step}+j.val)%{n})=true := by decide +kernel\n'
    checks+=f'''theorem all_rows (r : Fin {n}) : address r.val=true := by
  have h : ∀ b : Fin {blocks}, ∀ j : Fin {step}, address ((b.val*{step}+j.val)%{n})=true := by
    intro b
    fin_cases b
'''
    checks+=''.join(f'    · exact part{b}\n' for b in range(blocks))
    checks+=f'''  let b : Fin {blocks} := ⟨r.val/{step},by omega⟩
  let j : Fin {step} := ⟨r.val%{step},by omega⟩
  have e : (b.val*{step}+j.val)%{n}=r.val := by simp only [b,j];omega
  exact e ▸ h b j
#print axioms all_rows
end {ns}
'''
    (work/f'SparseChecks{d}.lean').write_text(checks)
    out=f'''import SparseChecks{d}
import CellLift
{head}
open ResearchVerification.Friedland.SquareH2
def rowIndex : Row {a} {d} ≃ Fin {n} :=
  ((Equiv.refl (Fin {a})).prodCongr finProdFinEquiv).trans finProdFinEquiv

theorem witness : DistinguishedGrid.Witness (A:=Fin {a}) (B:=Fin {d}) (0 : Fin {g}) := by
  refine cell_witness 0 data rowIndex.symm ?_ ?_ ?_
  · simp [Col,MiniCell.CellCol]
  · decide +kernel
  · rintro ⟨i,j,k⟩
    have hp := all_rows (rowIndex (i,j,k))
    have hi : (rowIndex (i,j,k)).val/{d*d}=i.val := by
      change (k.val+{d}*j.val+{d*d}*i.val)/{d*d}=i.val
      omega
    have hj : (rowIndex (i,j,k)).val/{d}%{d}=j.val := by
      change (k.val+{d}*j.val+{d*d}*i.val)/{d}%{d}=j.val
      omega
    have hk : (rowIndex (i,j,k)).val%{d}=k.val := by
      change (k.val+{d}*j.val+{d*d}*i.val)%{d}=k.val
      omega
    unfold address at hp
    rw [hi,hj,hk] at hp
    exact hp

theorem square : SquareWidthAnchors.BoundedSquare {a} {g*d} :=
  DistinguishedGrid.bounded {a} {d} {g} {g*d} 0 (by decide) (by decide) witness
#print axioms witness
#print axioms square
end {ns}
'''
    (work/f'SparseGrid{d}.lean').write_text(out)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for d,g in ((7,31),(9,49),(11,71)):
        if len(sys.argv)==2 or str(d) in sys.argv[2:]:emit(Path(sys.argv[1]),d,g)
