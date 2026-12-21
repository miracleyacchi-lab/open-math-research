#!/usr/bin/env python3
"""Materialize the same packed certificate in bounded-height word trees."""
from pathlib import Path
import sys
import re
from generate import data
import json
def tree(xs):
    if len(xs)==1:return f'.leaf {hex(xs[0])}'
    return f'.fork ({tree(xs[::2])}) ({tree(xs[1::2])})'
def generate(a,b,c):
    fields=data(a,b,c,json.loads(Path(f'wit-{a}-{b}-{c}.json').read_text()))
    r=(a*b*c+a+b+c-3)//(a+b+c-2);n=a*b*c
    name=f'F{a}_{b}_{c}'
    def cut(v,h):
        raw=v.to_bytes((r*h*n+7)//8,'little')
        return [int.from_bytes(raw[(i*n)//8:((i+1)*n+7)//8],'little') >> ((i*n)%8)&((1<<n)-1) for i in range(r*h)]
    mod='import PackedGF2Fast\nnamespace RectangularH3.FastBinary\n\n'+f'def {name} : Data :=\n  ⟨'
    sub=[]
    def split(xs, arm, j=1):
        if len(xs)<=48:
            sub.append(f'def {name}_{arm}{j} : Tree := {tree(xs)}')
            return f'{name}_{arm}{j}'
        return f'.fork ({split(xs[::2],arm,j*2)}) ({split(xs[1::2],arm,j*2+1)})'
    expr=[split(cut(v,h),arm) for v,h,arm in zip(fields[3:],(a,b,c),'uvw')]
    mod=mod.replace(f'def {name} : Data :=','\n'.join(sub)+f'\n\ndef {name} : Data :=')
    mod+=',\n   '.join([*(hex(x) for x in fields[:3]),*expr])
    mod+=f'''⟩

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 64000000 in
theorem {name}_verified : check {name} {a} {b} {c} {r} = true := by rfl

#print axioms {name}_verified
end RectangularH3.FastBinary
'''
    if n >= 2500:
        head,tail=mod.split('set_option maxRecDepth',1)
        mod=head.replace('import PackedGF2Fast','import FastRows')
        mod+='\nset_option maxRecDepth 16384\nset_option exponentiation.threshold 4096\nset_option maxHeartbeats 64000000\n'
        for i in range(a):
            mod+=f'private theorem {name}_slice{i} : checkSlice {name} {a} {b} {c} {r} {i} = true := by rfl\n'
        proof='slice_zero'
        for i in range(a):proof=f'(slice_step {proof} {name}_slice{i})'
        mod+=f'theorem {name}_verified : check {name} {a} {b} {c} {r} = true := check_of_slices {proof}\n'
        mod+=f'#print axioms {name}_verified\nend RectangularH3.FastBinary\n'
    Path(f'FastGF2Data{a}_{b}_{c}.lean').write_text(mod)
if __name__=='__main__':
 for s in sys.argv[1:]: generate(*map(int,s.split('-')))

