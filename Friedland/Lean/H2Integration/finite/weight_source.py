"""Generate the last rescaling check. Each selector is checked in Lean.
Columns of the free coordinates have the existing archived order.
"""
from unit_names import unit_name
from restrict_blocks import local_chart,decode,inv,digest,mul,matrices,np,HERE,sha
from emit_rows import vector
import argparse,json
from pathlib import Path

def arr(vals):
    return '#['+','.join(map(str,vals))+']'

def render(key,rec,core,prior):
    c=rec['case']
    a,h,q,n,b,N,r=[c[t] for t in ('a','h','q','templates','border','N','d')]
    groups,marks,pure,w=local_chart(rec,core)
    labels=[i for i,(_,free,_) in enumerate(groups) for _ in free]
    masks=[sum(((1<<39)-1)<<(j*39) for j,l in enumerate(labels) if l==i) for i in range(a)]
    result=[]
    for M,p,j,old in zip(matrices(a,h,c['k'],marks,pure),rec['p'],rec['j'],prior['borders'],strict=True):
        S=(M[j,b:]-mul(mul(M[j,:b],inv(M[p,:b])),M[p,b:]))%1009
        assert digest(S)==old[3]
        result.append(np.hstack([(mul(S[:,piv],Z)+S[:,free])%1009 for piv,free,Z in groups]))
    bot=[divmod(i,r) for i in core['bot']]
    assert digest(np.stack([result[t%n][l]*w[t,labels]%1009 for t,l in bot]))==core['last'][1]
    assert len(bot)==len(labels)==N and len(result)==n
    unit=unit_name(key,'last')
    last=unit+'.a'
    if key=='8_33':unit='Units83';last='c8_33_lastA'
    labs=arr(labels)
    slices=arr(map(hex,masks))
    lines=arr(vector(R,10) for R in result)
    pairs=arr(f'({i},{j})' for i,j in bot)
    return f'''import WeightProof
import {unit}

namespace ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.W{key}
open _root_.Friedland.Word.Numeric HeadCoreFiniteKernel
set_option maxRecDepth 36000
set_option maxHeartbeats 32000000

def labels: Array (Fin {a}) := {labs}
def masks: Array ℕ := {slices}
def indices: Array (Fin {q} × Fin {r}) := {pairs}
def blocks: Array (Array ℕ) := {lines}
def label (i:Fin {N}) := labels[i.val]?.getD 0
def mask (l:Fin {a}) := masks[l.val]?.getD 0
def bot (i:Fin {N}) := indices[i.val]?.getD (0,0)
def R (t:Fin {n}) := blocks[t.val]?.getD #[]
def template (t:Fin {q}) : Fin {n} := ⟨t.val%{n},Nat.mod_lt _ (by decide)⟩

theorem layout : masksAgree label mask := by decide +kernel
theorem products : weightedRows label mask R template bot {last} := by decide +kernel
theorem final_equality :
    restricted label (fun i l=>(scaleInt i l:F)) (fun t=>rectangle {r} {N} (R t)) template bot=
      mat {N} {last} :=
  weighted_rows label mask R template bot {last} (by decide) layout products
#print axioms layout
#print axioms products
#print axioms final_equality
end ResearchVerification.Friedland.SquareH2.PivotWitness.Mark.W{key}
'''

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('keys',nargs='+')
    a=p.parse_args()
    f=HERE/'templates61.json'
    data,cores,prior=[json.loads(x.read_bytes()) for x in (f,HERE/'core61.json',HERE.parent/'records/integration/inverses61.json')]
    assert sha(f.read_bytes())==prior['certificate_file']
    for k in (data if a.keys==['all'] else a.keys):
        s=render(k,decode(data[k]),decode(cores[k]),prior['results'][k])
        (a.out/('Weight'+k+'.lean')).write_text(s)
        print(k,sha(s.encode()))
