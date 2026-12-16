"""Turn the pre-existing deterministic untrusted five-tools generator outputs
into column-major transpose packets. Requires NumPy. The Lean proofs
independently check all operations; this script cannot certify a rank."""
import re,sys,os
from pathlib import Path
import numpy as np
def stage(tag,first=0,end=None,step=7):
    inp=next(Path('five-tools/seeds').glob(tag+'-*.in'))
    (a,b,c,n,s,f),A,B,C,*anchors=[list(map(int,line.split())) for line in inp.read_text().splitlines() if line]
    assert a<=n and 0<s+f<=12 and 2*n<65535
    ident=tag.replace('-','_');L='L'+ident;R='rev'+ident
    src=f'Five{ident}W28';prefix=f'Zip{ident}W29';r=s+f
    rev=sum((v<<(16*k))for k,v in enumerate(j for z in range(n) for j in (lambda slots:slots + [65535]*(2-len(slots)))([j for j,v in enumerate(B) if v==z])))
    assert all(B.count(z)<=2 for z in range(n))
    ns='RectangularH3.OrbitFixed28.Five.Packed'
    def emit(file,data):
        p=Path(file)
        if p.exists():assert p.read_text()==data
        else:p.write_text(data)
    layout=(Path(src+'Layout.lean').read_text().replace('import OrbitFiveCore28','import OrbitZipLookup29'))
    layout=layout.replace('namespace RectangularH3.OrbitFixed28.Five\n',f'namespace {ns}\n').replace('end RectangularH3.OrbitFixed28.Five\n',f'def {R} : Nat := {hex(rev)}\nend {ns}\n')
    emit(prefix+'Layout.lean',layout)
    regs=[]
    for h in range(n):
        original=f'{src}B{h}';module=f'{prefix}B{h}';regs.append(module)
        if h<first or (end is not None and h>=end):continue
        text=Path(original+'.lean').read_text()
        parts=text.split('private theorem v :')[0].splitlines()
        rows,enc,dec,_,_=parts[-1].strip().split(', ')
        width=int(rows);begin=parts[-3]
        assert begin.startswith('  ⟨0x')
        reg=f'M{ident}h{h}'
        defs=[]
        def split(words,arm,loc=1):
            if len(words)<=10:
                name=f'{reg}{arm}{loc}'
                defs.append(f'private noncomputable def {name} : FastBinary.Tree := compact5_tree% "'+':'.join(words)+'"')
                return name
            return f'.fork ({split(words[::2],arm,loc*2)}) ({split(words[1::2],arm,loc*2+1)})'
        def words(arm,m):
            data=np.zeros((r*m,width+1),dtype=np.uint8)
            seen=set()
            for loc,seq in re.findall(r'private (?:noncomputable )?def D'+ident+r'h'+str(h)+arm+r'(\d+) : FastBinary.Tree := \w+% "([^"]+)"',text):
                bits=bin(int(loc))[3:];stride=2**len(bits);low=int(bits[::-1] or '0',2)
                pairs=seq.split(':')
                assert len(pairs)==len(range(low,r*m,stride))
                for idx,word in zip(range(low,r*m,stride),pairs):
                    seen.add(idx)
                    v=np.frombuffer(word.encode(),dtype=np.uint8)[::-1]-97
                    assert np.all(v<=24)
                    data[idx,:2*len(v):2]=v%5;data[idx,1:2*len(v):2]=v//5
            assert seen==set(range(r*m)) and not data[:,width].any()
            for row in data[:,:width].reshape(r,m,width).transpose(1,2,0).reshape(m,r*width):
                z=row[::2].copy();v=row[1::2];z[:len(v)]+=5*v
                yield (z+97)[::-1].tobytes().lstrip(b'a').decode('ascii') or 'a'
        expr=[split(list(words(arm,m)),arm) for arm,m in zip('uvw',(a,b,c))]
        N=r*width
        code=f'''import {prefix}Layout
import OrbitCompactFive28
import KernelBool
namespace {ns}
set_option exponentiation.threshold 1048576
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000
'''+'\n'.join(defs)+f'''
noncomputable def {reg} : Data :=
{begin}
    {', '.join(expr)},
    {width}, {enc}, {dec}, fill 7 {N}, fill 511 {N}⟩
private theorem pre : (covered {R} {L} {b} {n} && validZip {reg} {a} {b} {c} {r}) = true := by kernel_bool_refl
private noncomputable def eachK (k : Nat) := Binary.checkRange (both {R} {L} {reg} {a} {b} {c} {s} {f} {n} {h} k) {a}
'''
        for j in range(0,c,step):
            k=min(step,c-j)
            code+=f'private theorem part{j} : Binary.checkRange (fun i => eachK ({j}+i)) {k} = true := by kernel_bool_refl\n'
        code+=f'''theorem {reg}_ok : sparse {R} {L} {reg} {a} {b} {c} {s} {f} {n} {h} = true := by
  rw [sparse,Bool.and_eq_true]
  refine ⟨pre,?_⟩
  have left0 : Binary.checkRange eachK 0 = true := rfl
'''
        for j in range(0,c,step):
            k=min(step,c-j)
            code+=f'  have left{j+k} := extendRows eachK {j} {k} left{j} part{j}\n'
        code+=f'  exact left{c}\n#print axioms {reg}_ok\nend {ns}\n'
        if tag!='12-69-70' or h>0:
            code=code.replace('import OrbitCompactFive28','import OrbitFastZip29').replace('compact5_tree%','fastzip_tree%')
        emit(module+'.lean',code)
        print(module,width,len(code),flush=True)
    out=''.join(f'import {m}\n' for m in regs)+f'''import OrbitZipSound29
import Mathlib.Tactic.FinCases
namespace {ns}
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem zipped_grid_{ident} : GridSpan {a} {b} {c} {s*n+f} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply Anchor.grid (s:={s}) (p:=5) (weightA {a} {n}) (picked {L}.B {b} {n}) (picked {L}.C {c} {n})
    (picked {L}.ax {f} {a}) (picked {L}.ay {f} {b}) (picked {L}.az {f} {c})
  intro h
  fin_cases h
'''
    for h in range(n):
        out+=f'  · exact good_zip (rev:={R}) (l:={L}) (a:={a}) (b:={b}) (c:={c}) (s:={s}) (f:={f}) (n:={n}) (h:={h}) (by decide) (by decide) (by decide) M{ident}h{h}_ok\n'
    out+=f'#print axioms zipped_grid_{ident}\nend {ns}\n'
    emit(prefix+'Grid.lean',out)
    emit('zip-'+tag+'.order','\n'.join([prefix+'Layout',*regs])+'\n')
if __name__=='__main__':stage(sys.argv[1],*map(int,sys.argv[2:]))
