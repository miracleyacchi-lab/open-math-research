"""Generate a case from the certified scatter, restriction, panel and scale data."""
from unit_names import unit_name
from emit_rows import HERE,decode,sha
from pathlib import Path
import argparse,json,re

def enumerated(xs):
    return '#['+','.join(xs)+']'

def cases(i,proof,indent=2):
    pad=' '*indent
    return ('\n'+pad).join([f'fin_cases {i}']+['· exact '+s for s in proof])

def choice(i,data):
    return 'revert '+i+'\n  '+''.join('refine Fin.cases '+x+' ?_\n  ' for x in data)+'exact fun t=>Fin.elim0 t'

def build(key,rec,core,d):
    c=rec['case']
    a,h,k,q,n,b,N,r,seed=[c[t] for t in ('a','h','k','q','templates','border','N','d','seed')]
    sizes=core['sizes']
    free=[h*h-m for m in sizes]
    assert len(sizes)==a and sum(free)==N and N
    units=[f'c{key}_d{i}' for i in range(a)]
    weights='W'+key
    panels=[f'LocalData.Panel{key}_{i}' for i in range(n)]
    pages=[]
    have=[]
    for name,entry in json.loads((d/'Scatter.json').read_bytes()).items():
        data=(d/(name+'.lean')).read_bytes()
        if sha(data)!=entry['source']:raise ValueError(name)
        selected=[u for u in units if b'def '+u.encode()+b'U ' in data]
        if selected:pages.append(name);have.extend(selected)
    assert sorted(have)==sorted(units)
    names=[]
    for name,entry in json.loads((d/'Restrict.json').read_bytes()).items():
        if entry['case']!=key:continue
        assert sha((d/(name+'.lean')).read_bytes())==entry['source']
        pages.append(name)
        names.extend(entry['blocks'])
    grid=[[f'Restrict{key}t{t}g{i}' for i in range(a)] for t in range(n)]
    assert sorted(names)==sorted(z for line in grid for i,z in enumerate(line))
    s=''.join('import '+name+'\n' for name in ['SeedRecord',*pages,'Weight'+key]+[f'Panel{key}_{i}' for i in range(n)])
    s+=f'''
namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close{key}
open LiteralParameterGlue _root_.Friedland.Word.Numeric
set_option maxRecDepth 32000
set_option maxHeartbeats 36000000

def m (i:Fin {a}) := ({enumerated(map(str,sizes))} : Array ℕ)[i.val]?.getD 0
def f (i:Fin {a}) := ({enumerated(map(str,free))} : Array ℕ)[i.val]?.getD 0
'''
    for char,tpe in [('R',f'Fin (m i)→Eqn {a} {h} {k}'),('C',f'Fin (m i)→Slot {a} {h}'),('U',f'Fin (f i)→Fin {h} × Fin {h}')]:
        s+=f'def d{char} (i:Fin {a}) : {tpe} := by\n  '+choice('i',[v+char for v in units])+'\n'
    for char in ['A','X','Y','Z']:
        s+=f'def d{char} (i:Fin {a}) : Array ℕ :=\n  ({enumerated(v+char for v in units)} : Array (Array ℕ))[i.val]?.getD #[]\n'
    for char,tpe in [('p',f'Fin {b} → LiteralParameterGlue.LE {a} {h} {k}'),('j',f'Fin {r} → LiteralParameterGlue.LE {a} {h} {k}'),('S','Array ℕ')]:
        s+=f'def d{char} (t:Fin {n}) : {tpe} := by\n  '+choice('t',[v+'.'+char for v in panels])+'\n'
    pairs=[f'⟨{i},⟨{z},by decide⟩⟩' for i,count in enumerate(free) for z in range(count)]
    s+=f'def coords : Array (Σ i,Fin (f i)) := {enumerated(pairs)}\ndef idx (z:Fin {N}) := coords[z.val]?.getD {pairs[0]}\n'
    for suffix in ('a','y'):
        s+=f'def block{suffix} (t:Fin {n}) (i:Fin {a}) : Array ℕ :=\n  let g:Array (Array (Array ℕ)) := '+enumerated(enumerated(z+'.'+suffix for z in line) for line in grid)+'\n  ((g[t.val]?.getD #[])[i.val]?).getD #[]\n'
    if key=='8_33':L,V,H=('c8_33_lastA','c8_33_lastX','c8_33_last')
    else:L,V,H=(unit_name(key,'last')+'.'+name for name in ['a','x','proof'])
    s+=f'''
theorem labels : (fun z=>(idx z).1)={weights}.label := by
  have h:∀ z,(idx z).1={weights}.label z:=by decide +kernel
  exact funext h

theorem complete : Nonempty (SeedRecord {a} {q} {h} {k} {n} {N} {r} {seed} (by decide) (by decide) (by decide)) := by
  refine ⟨?_⟩
  refine SeedRecord.mk (a:={a}) (q:={q}) (h:={h}) (k:={k}) (n:={n}) (u:={N}) (r:={r})
    (seed:={seed}) (hn:=by decide) (hk:=by decide) (hnq:=by decide) (by decide) (by decide)
    m f ?_ dR dC dU idx dA dX dY dZ ?_ ?_ (by decide +kernel) ?_ ?_ ?_ ?_
    dp dj dS {weights}.R blocka blocky ?_ ?_ ?_ ?_ {weights}.mask {weights}.bot {L} {V}
    ?_ ?_ (by decide) {H}
  · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    decide +kernel
'''
    s+='  · decide +kernel\n'
    for suffix in ('col','matches','','free','zero'):
        s+='  · intro i\n    '+cases('i',[v+suffix for v in units],4)+'\n'
    s+='  · intro t\n    '+cases('t',[v+'.panel_ok' for v in panels],4)+'\n'
    s+='  · decide +kernel\n  · decide +kernel\n  · intro t i\n'
    s+=('    fin_cases t\n    fin_cases i\n' if n==1 else '    fin_cases t <;> fin_cases i\n')
    s+=''.join('    · have he : '+z+'.x=dZ '+str(i)+' := by decide +kernel\n      have hp:='+z+'.proof\n      rw [he] at hp\n      exact hp\n' for line in grid for i,z in enumerate(line))
    s+=f'''  · rw [labels]
    exact {weights}.layout
  · rw [labels]
    exact {weights}.products
#print axioms complete
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.Close{key}
'''
    return s

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    ap=argparse.ArgumentParser()
    ap.add_argument('out',type=Path)
    ap.add_argument('keys',nargs='+')
    args=ap.parse_args()
    data,cores=[json.loads((HERE/f).read_bytes()) for f in ('templates61.json','core61.json')]
    for key in (data if args.keys==['all'] else args.keys):
        text=build(key,decode(data[key]),decode(cores[key]),args.out)
        (args.out/('Close'+key+'.lean')).write_text(text)
        print(key,sha(text.encode()))
