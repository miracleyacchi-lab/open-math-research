from pathlib import Path
import runpy,json
p=Path(__file__).resolve().parent.parent/'three-20270101'
V=runpy.run_path(str(p/'verify.py'))
T=V['T']
S={}
for q,f,rows in json.loads((p/'rows.json').read_text()):
    if len(set(T[q,f]))!=len(T[q,f]):continue
    s=sum(t.count(3) for t in rows)
    h=sum(t.count(2) for t in rows)
    d=s if q==2 else f-s
    if d>0 and (3**d).bit_length()==(f-h+1 if q==2 else h):S[q,f]=d
pairs=[]
for q,a in S:
    if q!=2:continue
    for r,e in S:
        if r!=3:continue
        both=set(T[q,a])&set(T[r,e])
        if both:pairs.append((a,e,min(both)))
def om(a,x):return a%x==0 and a//x%2==1
basis=[(a,e,p) for a,e,p in pairs if not any((a,e)!=(b,f) and om(a,b) and om(e,f) for b,f,_ in pairs)]
print('pairs',len(pairs),'basis',len(basis),basis)
for r,e in S:
    if r!=3:continue
    print('e',e,'d',S[r,e],'forbidden odd multiples of', [a for a,f,p in basis if om(e,f)])
