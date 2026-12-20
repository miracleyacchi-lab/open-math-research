import pathlib, os, hashlib, itertools, sys, re, collections, runpy, math
p=pathlib.Path('/tmp/centered-width-recovery')
dest=pathlib.Path(__file__).parent/'src'
f=runpy.run_path(str(p/'centered.py'))
tpl=pathlib.Path(sys.argv[1]).read_text()
def arr(xs):return '#['+', '.join(map(str,xs))+']'
for a,b in [(42,73)]:
 L=a+b-2
 cut=(math.isqrt((a+3)**2+8*(a-7)*L)-a-3)//2
 cs=[]
 for t in range(cut+1,L-5):
  E=a*b*L//(2*L+t);j=E//L
  if 1<=j<a and j*L<E<(j+1)*(L-j): cs.append(L+t)
 assert len(cs)==1,(a,b,cs)
 (c,)=cs;t=c-L
 R=f['ceil'](a*b*c,a+b+c-2)
 H=hashlib.sha256();f['check'](a,b,t,H,collections.Counter())
 M,K,d,e,X=f['graph'](a,b,t)
 T=[x*y for x,y in zip(M,d)];sig=sum(T)-sum(X);U=[];v=0
 for i in range(a):
  g=(i+2)%a;v+=T[i]-X[g]-(g+1)*sig//a+g*sig//a;U.append(v)
 shift=(min(T[i]-U[i] for i in range(a))-min(U))//2
 rec=[f['packet'](M[i],d[i],K[(i+2)%a],K[(i+3)%a],U[i]+shift) for i in range(a)]
 def bands(g,sec):
  i=(g-(3 if sec else 2))%a;q,mask=rec[i][2:];k=M[i]-q
  def chunk(off,n):
   return '['+', '.join(f'({str(flag).lower()},{len(list(ys))})' for flag,ys in itertools.groupby((j<d[i] and bool(mask>>(j+off)&1)==sec) for j in range(n)))+']'
  return f'({chunk(0,k)},{chunk(k,q)})'
 s=tpl[tpl.index('namespace RectangularH3.Centered.FloorRoster.NewBandPilot'):]
 nums={'25':str(a),'76':str(b),'1166':str(R),'157':str(c)}
 s=s.replace('exactGrid_25_76_157_band',f'exactGrid_{a}_{b}_{c}_band').replace('NewBandPilot',f'NewBand{a}_{b}_{c}')
 s=re.sub(r'\b(25|76|1166|157)\b',lambda m:nums[m[0]],s)
 for n,xs in [('literalTail',[x[2] for x in rec]),('literalMask',[x[3] for x in rec])]:
  s=re.sub(r'(def '+n+rf' \(i : Fin {a}\) : Nat := \()#\[[^\n]+?\]',lambda m:m[1]+arr(xs),s)
 for n,sec in [('primaryData',False),('secondaryData',True)]:
  s=re.sub(r'(def '+n+r' : Array Bands := )[^\n]+',lambda m:m[1]+arr([bands(g,sec) for g in range(a)]),s)
 m=f'CenteredPaired{a}_{b}_{c}Selection'
 with (dest/f'{m}.lean').open('x') as f0:f0.write('import CenteredPairedBandHelpers\n'+s)
 bound=2*L-5
 s=f'''import CenteredShapeEnvelope
import {m}

namespace RectangularH3.Centered.FloorRoster
private theorem classify_{a}_{b} :
    ∀ j : Fin {bound}, ResidueGridAudit.pairedShape {a} {b} j.val = true ↔ j.val = {c} := by
  decide +kernel

theorem paired_{a}_{b}_shape (j : ℕ)
    (h : ResidueGridAudit.pairedShape {a} {b} j = true) :
    GridSpan {a} {b} j (expected {a} {b} j) := by
  have hb : j < {bound} := by
    unfold ResidueGridAudit.pairedShape at h
    simp only [decide_eq_true_eq] at h
    have hh := h.2.2.2.2.2.1
    omega
  rcases (classify_{a}_{b} ⟨j,hb⟩).mp h with rfl
  exact NewBand{a}_{b}_{c}.exactGrid_{a}_{b}_{c}_band

#print axioms paired_{a}_{b}_shape
end RectangularH3.Centered.FloorRoster
'''
 with (dest/f'CenteredPairedWidth{a}_{b}.lean').open('x') as f0:f0.write(s)
 print(a,b,c,R,H.hexdigest(),m,f'CenteredPairedWidth{a}_{b}',sep='\t')
