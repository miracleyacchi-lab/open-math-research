"""Reuse only the free factor and inverse data in the prospective 10x92x97 packets.
The Lean kernel checks all literal tangent rows, not this serialization script."""
import sys
from pathlib import Path
a,b,c,s,n=10,92,97,3,151
q=f'{a}_{b}_{c}';N=a*b*c
K=[h for h in range(n) if h <= (N-1-h)%n]
def gen(h):
    p=f'Five{q}W28B{h}'
    name=f'Mixed{q}W29B{h}'
    reg=f'D{q}h{h}'
    src=Path(p+'.lean').read_text().split('private theorem v :')[0]
    assert src.startswith(f'import Five{q}W28Layout\n')
    src=src.replace(f'import Five{q}W28Layout','import OrbitFiveRadix29').replace('namespace RectangularH3.OrbitFixed28.Five','namespace RectangularH3.OrbitFixed28.Five.Radix29')
    last=src.splitlines()[-1].split(', ')
    assert len(last)==5
    src='\n'.join(src.splitlines()[:-1]+[', '.join([last[0],'0','0',*last[3:]])])+'\n'
    t=f'checkRow {reg} {a} {b} {c} {s} {n} {h}'
    src+=f'private theorem validData : valid {reg} {a} {b} {c} {s} = true := by kernel_bool_refl\n'
    step=200;end=N//n+1
    left=f'  have left0 : Binary.checkRange ({t}) 0 = true := rfl\n'
    for j in range(0,end,step):
        w=min(step,end-j)
        src+=f'private theorem part{j} : Binary.checkRange (fun i => {t} ({j}+i)) {w} = true := by kernel_bool_refl\n'
        left+=f'  have left{j+w} := extendRows ({t}) {j} {w} left{j} part{j}\n'
    src+=f'''theorem {reg}_ok : test {reg} {a} {b} {c} {s} {n} {h} = true := by
  rw [test,Bool.and_eq_true]
  refine ⟨validData,?_⟩
{left}  exact left{end}
#print axioms {reg}_ok
end RectangularH3.OrbitFixed28.Five.Radix29
'''
    path=Path(name+'.lean')
    assert not path.exists() or src==path.read_text()
    if not path.exists():path.write_text(src)
    return name
if __name__=='__main__':
    mods=[gen(h) for h in K]
    Path('mixed29.order').write_text('\n'.join(mods)+'\n')
