import json
from pathlib import Path

checks=[]
for m in range(70,2070,2):
    a=9;L=2*m-2;r=(a*m*m+a+2*m-3)//(a+2*m-2)
    assert r==9*m//2-15
    t={d:d*r//a for d in (2,3,4)}
    cor={d:max(0,d*(m*m-r)-L*t[d]) for d in (2,3,4)}
    assert (t[2],t[3],t[4])==(m-4,3*m//2-5,2*m-7)
    assert r-sum(t.values())==1
    assert (cor[2],cor[3],cor[4])==(m+22,0,46)
    assert sum(cor.values())<=L
    dif={d:cor[d]*(L-cor[d])-(t[d]+1)*(d-1) for d in (2,4)}
    assert dif[2]==m*m-3*m-525 and dif[4]==86*m-2190
    assert min(dif.values())>0
    checks.append({'m':m,'r':r,'t':t,'coranks':cor,'dimension_gaps':dif})
out={'status':'PASS','width_controls':len(checks),'checks':checks}
Path(__file__).with_name('FIXED_PAIR_OBSTRUCTION_CHECKS.json').write_text(json.dumps(out,indent=2)+'\n')
print('1000 exact width controls PASS')
