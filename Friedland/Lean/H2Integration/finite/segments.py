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
def startRow (i : ℕ) := clip (row 11 16 16 P (((sel >>> (12*i))%4096)%2967))
def z0 : State :=
  (groupRows 2640 35 startRow 62 0 &&& (mask * keep 2640 (clip q)), ops, clip q)
theorem covered : marked q=true := by decide +kernel
'''
        first='  apply Bool.and_eq_true_iff.mpr\n  refine ⟨covered,?_⟩\n'
    elif proposition.startswith('trimmed'):
        a,b,c,r,s,count=map(int,re.findall(r'\d+',proposition))
        w=a*b*c
        d=a+b+c
        setup=f'''def mask := geometric {w} {s*d}
def pivotRow := row {a} {b} {c} P
def q := mark pivotRow {r*d-s*d} {s*d} tail
def z0 : State := (groupRows {w} {d} pivotRow {s} 0 &&& (mask * keep {w} q),ops,q)
'''
        first='  apply Bool.and_eq_true_iff.mpr\n  refine ⟨by decide,?_⟩\n'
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
