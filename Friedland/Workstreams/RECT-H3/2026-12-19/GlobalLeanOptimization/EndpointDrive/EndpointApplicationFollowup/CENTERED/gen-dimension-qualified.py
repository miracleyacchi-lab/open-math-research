import sys,runpy,hashlib,re,itertools,pathlib,collections
p=pathlib.Path(sys.argv[1]); f=runpy.run_path(str(p))
c=int(sys.argv[2]); a,b=map(int,sys.argv[3:5]) if len(sys.argv)>3 else (25,76);t=c-a-b+2; R=f['ceil'](a*b*c,a+b+c-2); H=hashlib.sha256()
f['check'](a,b,t,H,collections.Counter())
M,K,d,e,X=f['graph'](a,b,t)
T=[x*y for x,y in zip(M,d)]; sig=sum(T)-sum(X); U=[]; s=0
for i in range(a):
 g=(i+2)%a;s+=T[i]-X[g]-(g+1)*sig//a+g*sig//a;U.append(s)
assert s==0
lam=(min(T[i]-U[i] for i in range(a))-min(U))//2
rec=[f['packet'](M[i],d[i],K[(i+2)%a],K[(i+3)%a],U[i]+lam) for i in range(a)]
def arr(xs):return '#['+', '.join(map(str,xs))+']'
def bands(g,sec):
 i=(g-(3 if sec else 2))%a; q,mask=rec[i][2:]; k=M[i]-q
 def chunk(offset,n):
  return '['+', '.join(f'({str(x).lower()},{len(list(y))})' for x,y in itertools.groupby((j<d[i] and bool(mask>>(j+offset)&1)==sec) for j in range(n)))+']'
 return f'({chunk(0,k)},{chunk(k,q)})'
s=pathlib.Path('/tmp/h3-conn/src/CenteredPaired157Actual.lean').read_text()
s=s[s.index('namespace RectangularH3.Centered.FloorRoster.NewBandPilot'):]
s=s.replace('exactGrid_25_76_157_band',f'exactGrid_{a}_{b}_{c}_band')
nums={'25':str(a),'76':str(b),'1166':str(R),'157':str(c)}
s=s.replace('NewBandPilot',f'NewBand{c}' if (a,b)==(25,76) else f'NewBand{a}_{b}_{c}')
s=re.sub(r'\b(25|76|1166|157)\b',lambda m:nums[m[0]],s)
for name,vals in [('literalTail',[x[2] for x in rec]),('literalMask',[x[3] for x in rec])]:
 s=re.sub(r'(?<=:= \()#\[[^\n]+?(?= : Array Nat\)\[i.val\]!)',lambda m:m[0],s) # kept for raw diagnostics
 s=re.sub(r'(def '+name+rf' \(i : Fin {a}\) : Nat := \()#\[[^\n]+?\]',lambda m:m[1]+arr(vals),s)
for name,sec in [('primaryData',False),('secondaryData',True)]:
 s=re.sub(r'(def '+name+r' : Array Bands := )[^\n]+',lambda m:m[1]+arr([bands(g,sec) for g in range(a)]),s)
out=pathlib.Path('/tmp/centered-next/src')/f'CenteredPaired{a}_{b}_{c}Selection.lean'
out.write_text('import CenteredPaired157Actual\n'+s)
print('paired',a,b,c,'R',R,'selected exact paper digest',H.hexdigest(),'source',out)
