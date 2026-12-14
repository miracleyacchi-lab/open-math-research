"""Break the existing binary sweep at verified intermediate states.
The initial matrix, pivot choices, length and final proposition are unchanged.
"""
from pathlib import Path
import re,sys
def segment(src,step=410):
    m=re.search(r'^theorem check : (.+?)=true := by decide \+kernel$',src,re.M)
    if not m:raise ValueError('Expected a terminal decision on the original sweep')
    before=src[:m.start()]
    proposition=m[1]
    if proposition=='Clip16.test P tail sel ops':
        w,count=2640,2170
        setup='''open Clip16
def mask := geometric 2640 2170
def q := mark (row 11 16 16 P) 688 2279 tail
def initial (p : Array Point) (v c u : ℕ) : State :=
  let f := row 11 16 16 p
  let m := mark f 688 2279 v
  let g := fun i => clip (f (((c >>> (12*i))%4096)%2967))
  (groupRows 2640 35 g 62 0 &&& (mask * keep 2640 (clip m)),u,clip m)
def z0 := initial P tail sel ops
theorem covered : marked q=true := by decide +kernel
'''
        setup+='''theorem doneClip (p : Array Point) (v c u : ℕ)
    (hm : marked (mark (row 11 16 16 p) 688 2279 v)=true)
    (h : pass 2640 mask 2170 (initial p v c u)=true) :
    Clip16.test p v c u=true := by
  unfold Clip16.test
  exact Bool.and_eq_true_iff.mpr ⟨hm,h⟩
'''
        first='  apply doneClip P tail sel ops covered\n'
    elif proposition.startswith('trimmed'):
        a,b,c,r,s,count=map(int,re.findall(r'\d+',proposition))
        w=a*b*c
        d=a+b+c
        setup=f'''def mask := geometric {w} {s*d}
def pivotRow := row {a} {b} {c} P
def q := mark pivotRow {r*d-s*d} {s*d} tail
def z0 : State := (groupRows {w} {d} pivotRow {s} 0 &&& (mask * keep {w} q),ops,q)
'''
        setup+=f'''theorem doneTrim (p : Array Point) (v u : ℕ)
    (h : pass {w} mask {count}
      (groupRows {w} {d} (row {a} {b} {c} p) {s} 0 &&&
        (mask * keep {w} (mark (row {a} {b} {c} p) {r*d-s*d} {s*d} v)),u,
          mark (row {a} {b} {c} p) {r*d-s*d} {s*d} v)=true) :
    trimmed {a} {b} {c} {r} p {s} v {count} u=true := by
  unfold trimmed
  exact Bool.and_eq_true_iff.mpr ⟨by decide,h⟩
'''
        first='  apply doneTrim P tail ops\n'
    elif proposition.startswith('selected'):
        a,b,c,r,s,k,l=map(int,re.findall(r'\d+',proposition))
        w=a*b*c
        count=k*l
        setup=f'''def mask := geometric {w} {count}
def z0 := start {a} {b} {c} {r} P {s} tail {k} sel {l} ops
'''
        first='  apply PivotSteps.select _ _ _ _ _ _ _ _ _ _ _ (by decide)\n'
    else:raise ValueError(proposition)
    src=before+'open PivotSteps\n'+setup
    rest=count
    steps=[]
    while rest>850:
        i=len(steps)
        size=min(step,rest-450)
        rest-=size
        src+=f'''def z{i+1} : State := eval% ((advance {w} mask {size} z{i}).getD (0,0,0))
theorem step{i} : advance {w} mask {size} z{i}=some z{i+1} := by decide +kernel
'''
        steps.append(f'(PivotSteps.append {w} mask {size} {rest} z{i} z{i+1} step{i} ')
    src+=f'''theorem lastStep : pass {w} mask {rest} z{len(steps)}=true := by decide +kernel
theorem check : {proposition}=true := by
{first}  exact {''.join(steps)}lastStep{')'*len(steps)}
#print axioms check'''
    return src+m.string[m.end():]

def generate(work,names):
    for name in names:
        new=segment((work/(name+'.lean')).read_text())
        (work/('Part'+name+'.lean')).write_text(new)
if __name__=='__main__':
    generate(Path(sys.argv[1]),sys.argv[2:])

def respace_wide(src, base=58):
    """Repeat the original 32-bit pivot sweep, with shorter intervals at the start."""
    first=src.index('def z1 : State')
    m=re.search(r'^def mask := geometric (\d+) (\d+)$',src,re.M)
    w,n=map(int,m.groups())
    if (w,n)!=(4212,3604):raise ValueError('Unexpected wide certificate')
    prefix=src[:first]
    state=0
    remaining=n
    steps=[]
    while remaining>420:
        size=min(base*3,base*n//remaining)
        remaining-=size
        nxt=state+1
        prefix+=f'''def z{nxt} : State := eval% ((advance {w} mask {size} z{state}).getD (0,0,0))
theorem step{state} : advance {w} mask {size} z{state}=some z{nxt} := by decide +kernel
'''
        steps.append(f'(Wide.append {w} mask {size} {remaining} z{state} z{nxt} step{state} ')
        state=nxt
    prefix+=f'theorem lastStep : pass {w} mask {remaining} z{state}=true := by decide +kernel\n'
    prefix+=src[src.index('theorem check : Wide.selected'):src.index('  exact (Wide.append')]
    return prefix+'  exact '+''.join(steps)+'lastStep'+')'*state+'\n#print axioms check\n'+src[src.index('end Friedland.Binary.Cut4212'):]
