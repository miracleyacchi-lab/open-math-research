from pathlib import Path
import re,sys
import numpy as np
for d,g in [(9,49),(11,71)]:
 a=d+2
 n=a*d*d
 text=Path('../combined/Grid%d.lean'%d).read_text()
 def array(name):
    t=re.search('def '+name+r' : Array [^\n]*? := #\[(.*?)\]',text,re.S)
    return np.array([int(x) for x in t.group(1).split(',')],dtype=np.int64)
 xr,xc=[array(k+'Data').reshape(g,a)%1009 for k in ('xr','xc')]
 y,z=[array(k+'Data').reshape(g,d)%1009 for k in ('y','z')]
 sel=array('selected').tolist()
 i,j,k=np.unravel_index(np.arange(n),(a,d,d))
 M=np.zeros((n,n),dtype=np.int64)
 for t,c in enumerate(sel):
    if c<a:M[:,t]=(i==c)*y[0,j]*z[0,k]
    elif c<a+g*d:
        h,r=divmod(int(c)-a,d)
        M[:,t]=(j==r)*xc[h,i]*z[h,k]
    else:
        h,r=divmod(int(c)-a-g*d,d)
        M[:,t]=(k==r)*xr[h,i]*y[h,j]
 M%=1009
 rows=[]
 for row in M:
    ix=np.nonzero(row)[0]
    w=sum((int(row[l])+1024*int(l))<<(21*p) for p,l in enumerate(ix))
    rows.append('decompress %s %d'%(hex(w),len(ix)))
 opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
 code=Path('algo').read_text()
 names=[]
 for m in range(0,n,30):
    names.append('rows%d'%m)
    code+='def %s : List ℕ := [%s]\n'%(names[-1],','.join(rows[m:m+30]))
 code+=opts+'def results : Array ℕ := eval%% ((candidate %d (%s)).map (repack %d))\n'%(n,' ++ '.join(names),n)
 raw=Path('SparseData%d.lean'%d).read_text()
 expected=re.findall('0x[0-9a-f]+',raw.split('def block0')[1])
 assert len(expected)==n+2
 local='import Mathlib.Tactic.Eval\nopen Nat\n'+code+opts+'def first : ℕ := eval% (results[0]?.getD 0)\nexample : first = '+expected[sel[0]]+' := by decide +kernel\n'
 Path('Test%d.lean'%d).write_text(local)
 for m in range(0,n+2,16):
    def tree(lo,hi):
        if lo+1==hi:return ('(eval%% (results[%d]?.getD 0))'%sel.index(lo)) if lo in sel else '0'
        mid=(lo+hi)//2
        return f'(if i < {mid} then {tree(lo,mid)} else {tree(mid,hi)})'
    code+=opts+f'def block{m} (i : ℕ) : ℕ := {tree(m,min(n+2,m+16))}\n'
 raw=raw[:raw.index('def block0')]+code+raw[raw.index('def value'):]
 Path('Compact%d.lean'%d).write_text(raw)
