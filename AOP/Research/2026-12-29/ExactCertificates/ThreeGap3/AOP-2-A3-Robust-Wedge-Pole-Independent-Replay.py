import itertools
import numpy as np
R={"prime":1009,"pair":{"P":[[1,2,1],[2,1,3],[1,4,2]],"F":1009,"samples":[{"g":[992,264,694],"h":[437,261,996],"T":[[399,164,468],[922,856,393],[573,449,763]],"ka":[596,637,1],"kb":[497,319,1],"w1":[892,73,175],"w2":[841,374,64],"grad":[[0,182,721,749,0,135,885,356,0],[470,378,644,552,660,564,765,117,888]],"vec":[485,638,584,853,59,636,870,874,101]},{"g":[533,116,787],"h":[88,272,486],"T":[[129,63,1008],[159,62,726],[416,766,434]],"ka":[281,993,1],"kb":[586,765,1],"w1":[109,194,399],"w2":[570,316,892],"grad":[[0,325,295,766,0,983,333,159,0],[167,344,837,591,104,255,198,947,738]],"vec":[581,138,364,599,764,509,405,968,740]},{"g":[95,216,986],"h":[254,492,105],"T":[[802,198,751],[3,193,620],[276,363,369]],"ka":[466,888,1],"kb":[671,264,1],"w1":[723,190,139],"w2":[41,926,856],"grad":[[0,599,929,826,0,162,671,774,0],[335,423,795,638,295,102,87,174,379]],"vec":[382,531,371,727,374,191,654,571,931]},{"g":[343,240,750],"h":[765,811,896],"T":[[919,495,843],[266,311,121],[438,967,432]],"ka":[193,726,1],"kb":[731,121,1],"w1":[986,793,802],"w2":[197,380,490],"grad":[[0,530,73,91,0,884,364,769,0],[70,207,245,506,195,246,163,848,744]],"vec":[514,341,838,835,658,105,590,42,479]},{"g":[602,794,299],"h":[658,994,899],"T":[[892,872,182],[989,353,323],[849,716,133]],"ka":[672,701,1],"kb":[41,450,1],"w1":[371,772,422],"w2":[228,772,510],"grad":[[0,788,194,858,0,731,145,613,0],[972,809,940,241,526,296,581,394,520]],"vec":[841,865,527,450,674,210,361,886,303]},{"g":[985,763,364],"h":[509,875,318],"T":[[515,172,528],[66,850,252],[320,373,654]],"ka":[730,959,1],"kb":[811,87,1],"w1":[27,632,689],"w2":[755,202,278],"grad":[[0,929,607,820,0,554,966,467,0],[435,21,618,233,289,806,861,336,285]],"vec":[205,409,443,912,530,130,560,945,841]},{"g":[939,170,885],"h":[479,420,16],"T":[[379,856,807],[63,172,602],[244,737,312]],"ka":[551,856,1],"kb":[533,825,1],"w1":[241,221,900],"w2":[724,35,703],"grad":[[0,583,992,551,0,1,722,618,0],[5,501,549,0,804,491,356,252,200]],"vec":[936,363,920,582,672,986,795,221,57]},{"g":[649,467,106],"h":[642,301,349],"T":[[123,646,364],[753,814,646],[896,295,50]],"ka":[105,165,1],"kb":[136,886,1],"w1":[647,517,51],"w2":[924,607,491],"grad":[[0,659,854,583,0,659,599,356,0],[519,631,720,106,917,311,231,992,582]],"vec":[500,228,851,451,20,588,710,687,825]},{"g":[289,181,564],"h":[593,861,1003],"T":[[600,126,203],[636,955,481],[986,539,563]],"ka":[591,615,1],"kb":[646,545,1],"w1":[437,601,102],"w2":[438,18,439],"grad":[[0,36,256,564,0,129,66,44,0],[873,836,400,486,502,557,747,987,643]],"vec":[705,803,133,898,728,490,280,827,382]}],"rank":9},"single":{"F":1009,"data":[{"U":[[1,2,1],[2,1,3],[1,4,2]],"Uinv":[[2,0,1008],[202,807,202],[604,404,606]],"a":[[1,2,1],[2,1,4]],"w":[[94,637],[84,413]]},{"U":[[2,1,2],[1,3,1],[3,2,1]],"Uinv":[[908,706,505],[807,404,0],[707,101,504]],"a":[[2,1,3],[1,3,2]],"w":[[189,385],[370,649]]}],"samples":[{"g":[158,742,707],"sym":[[255,260,782],[260,219,851],[782,851,20]],"T":[[8,206,899],[256,464,900],[973,495,461]],"params":[{"lam":[742,845],"v":[414,311,86],"tv":[716,349,0],"v2":[933,846,984],"rhs":[58,161,974]},{"lam":[52,398],"v":[502,237,952],"tv":[854,896,0],"v2":[160,441,690],"rhs":[717,295,424]}],"cs":[37,49],"h":[960,37],"part":[942,835,0],"residual":[216,305],"q":[520,132,119],"w":[152,207,302],"wedge":[544,955,316,577,656,291,207,290,913]},{"g":[31,527,410],"sym":[[625,604,450],[604,550,959],[450,959,442]],"T":[[248,703,340],[991,585,222],[764,812,6]],"params":[{"lam":[984,607],"v":[180,557,385],"tv":[275,898,0],"v2":[477,396,692],"rhs":[857,114,991]},{"lam":[271,294],"v":[836,144,392],"tv":[580,756,0],"v2":[162,818,959],"rhs":[572,673,276]}],"cs":[533,300],"h":[709,533],"part":[595,688,0],"residual":[254,593],"q":[391,980,967],"w":[34,138,667],"wedge":[564,991,746,105,915,3,551,115,430]},{"g":[840,893,290],"sym":[[108,213,387],[213,14,421],[387,421,478]],"T":[[274,148,141],[320,400,353],[478,666,447]],"params":[{"lam":[957,948],"v":[835,844,713],"tv":[846,174,0],"v2":[416,601,829],"rhs":[677,104,301]},{"lam":[157,218],"v":[532,811,907],"tv":[196,790,0],"v2":[254,980,427],"rhs":[48,922,87]}],"cs":[782,146],"h":[863,782],"part":[506,63,0],"residual":[46,944],"q":[934,864,823],"w":[181,241,979],"wedge":[254,343,996,479,638,941,911,408,265]},{"g":[10,440,588],"sym":[[933,344,803],[344,834,65],[803,65,96]],"T":[[396,438,383],[331,34,218],[209,321,412]],"params":[{"lam":[193,302],"v":[797,688,392],"tv":[475,393,0],"v2":[501,203,1007],"rhs":[694,780,615]},{"lam":[86,611],"v":[783,910,471],"tv":[211,699,0],"v2":[211,982,195],"rhs":[628,192,740]}],"cs":[413,644],"h":[365,413],"part":[394,484,0],"residual":[279,824],"q":[150,820,536],"w":[733,924,842],"wedge":[689,610,501,590,830,625,338,212,570]},{"g":[531,93,211],"sym":[[54,284,783],[284,528,207],[783,207,707]],"T":[[992,658,258],[79,559,523],[458,527,362]],"params":[{"lam":[671,238],"v":[138,571,614],"tv":[931,564,0],"v2":[473,650,538],"rhs":[786,809,560]},{"lam":[581,649],"v":[802,510,14],"tv":[881,916,0],"v2":[263,760,222],"rhs":[151,279,748]}],"cs":[698,225],"h":[784,698],"part":[401,744,0],"residual":[30,579],"q":[87,565,710],"w":[308,863,731],"wedge":[159,748,665,222,741,478,57,706,942]},{"g":[415,829,894],"sym":[[187,686,909],[686,919,904],[909,904,354]],"T":[[990,308,717],[411,505,421],[966,308,576]],"params":[{"lam":[866,192],"v":[241,915,625],"tv":[976,973,0],"v2":[840,814,624],"rhs":[293,90,67]},{"lam":[515,676],"v":[697,525,879],"tv":[168,425,0],"v2":[730,602,638],"rhs":[241,754,815]}],"cs":[1006,783],"h":[226,1006],"part":[884,478,0],"residual":[773,104],"q":[323,531,334],"w":[465,853,717],"wedge":[241,937,492,929,300,911,657,403,30]},{"g":[293,686,927],"sym":[[750,935,615],[935,722,262],[615,262,57]],"T":[[526,871,956],[953,710,171],[497,489,996]],"params":[{"lam":[15,610],"v":[226,640,437],"tv":[807,267,0],"v2":[673,881,918],"rhs":[141,202,1007]},{"lam":[925,523],"v":[355,476,794],"tv":[194,879,0],"v2":[639,661,741],"rhs":[952,783,360]}],"cs":[64,598],"h":[411,64],"part":[972,111,0],"residual":[941,1],"q":[449,599,121],"w":[1007,82,738],"wedge":[136,1007,478,82,266,738,326,357,721]},{"g":[663,727,526],"sym":[[766,177,578],[177,795,842],[578,842,233]],"T":[[721,434,984],[418,287,455],[285,485,574]],"params":[{"lam":[913,92],"v":[88,909,272],"tv":[742,199,0],"v2":[911,967,594],"rhs":[1000,568,191]},{"lam":[853,121],"v":[818,207,783],"tv":[327,510,0],"v2":[951,923,65],"rhs":[98,208,434]}],"cs":[380,591],"h":[418,380],"part":[894,849,0],"residual":[78,484],"q":[143,303,577],"w":[516,682,758],"wedge":[897,521,728,145,602,605,300,655,382]},{"g":[485,864,274],"sym":[[84,486,785],[486,313,421],[785,421,584]],"T":[[539,596,917],[442,812,686],[500,808,282]],"params":[{"lam":[107,245],"v":[597,459,78],"tv":[654,644,0],"v2":[597,912,512],"rhs":[36,415,81]},{"lam":[727,27],"v":[472,808,217],"tv":[673,294,0],"v2":[707,129,179],"rhs":[879,274,487]}],"cs":[420,607],"h":[402,420],"part":[636,190,0],"residual":[997,514],"q":[103,505,842],"w":[143,851,801],"wedge":[302,854,887,517,478,42,706,570,256]}],"rank":9},"notes":"All T arise by rational diagonal-metric formulas, rank9 pair AND rank9 local residues. Exact GF1009 execution above. Lift to characteristic zero by the rational identities and nonzero pivots, not by lifting an arbitrary modular solution."}
p=R['prime'];I=np.eye(3,dtype=np.int64);z=np.array([[1,0],[0,1],[1,1]],dtype=np.int64)
D=np.array([[int(z[i,0]*z[j,1]-z[i,1]*z[j,0]) for j in range(3)] for i in range(3)],dtype=np.int64)%p
def arr(a):return np.array(a,dtype=np.int64)%p
def rr(A):
 A=arr(A);i=0;pc=[]
 for j in range(A.shape[1]):
  v=np.flatnonzero(A[i:,j])
  if not len(v):continue
  k=i+int(v[0]);A[[i,k]]=A[[k,i]];A[i]=A[i]*pow(int(A[i,j]),-1,p)%p
  h=A[:,j].copy();h[i]=0;A=(A-h[:,None]*A[i:i+1])%p
  pc.append(j);i+=1
  if i==len(A):break
 return A,pc
def inverse(A):return rr(np.concatenate([arr(A),I],axis=1))[0][:,3:]
def rank(A):return len(rr(A)[1])
def M(T):return T*D%p
def proj(F):return (z[:,0]*F[:,1]-z[:,1]*F[:,0])%p
def cyclic(T):return rank(np.stack([I.ravel(),T.ravel(),(T@T%p).ravel()]))==3
def gradient_local(T):
 m=M(T);g=np.zeros((3,3),dtype=np.int64)
 for i,j,k in [(0,1,2),(0,2,1)]:
  for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:
   g[a,b]=(g[a,b]+D[a,b]*m[b,c]*m[c,a])%p
 return g
base=arr(R['pair']['P']);inv=inverse(base)
out=[]
for s in R['pair']['samples']:
 G1=np.diag(s['g']);G2=inv.T@np.diag(s['h'])@inv%p
 T=inverse(G1)@G2%p;T2=inv@T@base%p
 assert np.array_equal(T,arr(s['T'])) and cyclic(T)
 assert rank(M(T))==rank(M(T2))==2
 ka,kb=arr(s['ka']),arr(s['kb'])
 assert not np.any(M(T)@ka%p) and not np.any(M(T2)@kb%p)
 w1=proj(T@T@ (ka[:,None]*z)%p);w2=proj(T2@T2@(kb[:,None]*z)%p)
 assert np.array_equal(w1,arr(s['w1'])) and np.array_equal(w2,arr(s['w2']))
 g1=gradient_local(T);g2=gradient_local(T2)
 g2orig=np.array([sum((g2*(inv@E@base%p)).ravel())%p for E in np.eye(9,dtype=np.int64).reshape(9,3,3)])
 assert np.array_equal(g1.ravel(),arr(s['grad'][0])) and np.array_equal(g2orig,arr(s['grad'][1]))
 assert rank([g1.ravel(),g2orig])==2
 vec=np.outer(w1,w2).ravel()%p
 assert np.array_equal(vec,arr(s['vec']));out.append(vec)
assert rank(out)==9
print('Pair: 9 metric-rational simultaneous poles, both rank2, cyclic, independent gradients, cross wedge rank9 PASS')
out=[]
data=R['single']['data']
Us=[arr(x['U']) for x in data];Ui=[inverse(x) for x in Us]
aa=[arr(x['a']) for x in data];ww=[arr(x['w']) for x in data]
def H(l,lam):return sum(lam[k]*np.outer(aa[l][k],ww[l][k]) for k in range(2))%p
for s in R['single']['samples']:
 T=inverse(np.diag(s['g']))@arr(s['sym'])%p;T2=T@T%p
 assert np.array_equal(T,arr(s['T'])) and cyclic(T)
 m=M(T);assert rank(m)==2 and np.all(T[~np.eye(3,dtype=bool)])
 # Raw null convention: free coordinate last, normalized 1.
 A,pc=rr(m);f=next(i for i in range(3) if i not in pc);ker=np.zeros(3,dtype=np.int64);ker[f]=1
 for i,j in enumerate(pc):ker[j]=(-A[i,f])%p
 w=proj(T2@(ker[:,None]*z)%p);assert np.array_equal(w,arr(s['w']))
 leftR,pc=rr(m.T);f=next(i for i in range(3) if i not in pc);left=np.zeros(3,dtype=np.int64);left[f]=1
 for i,j in enumerate(pc):left[j]=(-leftR[i,f])%p
 cs=[];rhs=[];lams=[];vs=[];tvs=[];v2s=[]
 for l,param in enumerate(s['params']):
  lam=arr(param['lam']);v=aa[l].T@lam%p;tv=T@v%p;v2=T2@v%p
  c=Ui[l]@tv%p;assert c[-1]==0 and np.any((Ui[l]@T@Us[l][:,:2]%p)[-1])
  rv=proj(H(l,c[:2])-T@H(l,lam))
  assert np.array_equal(v,arr(param['v'])) and np.array_equal(Ui[l]@tv%p,arr(param['tv'])) and np.array_equal(Ui[l]@v2%p,arr(param['v2'])) and np.array_equal(rv,arr(param['rhs']))
  cs.append(int(left@rv%p));rhs.append(rv);lams.append(lam);v2s.append(v2)
 # Raw left null might be normalized differently; verify common scaling.
 cr=arr(s['cs']);cs=arr(cs)
 j=next(j for j,x in enumerate(cs) if x)
 assert np.array_equal(cr,cr[j]*pow(int(cs[j]),-1,p)*cs%p)
 h=arr(s['h']);assert np.array_equal(h,[-cr[1]%p,cr[0]]) and np.any(cr)
 part=arr(s['part']);assert np.array_equal(m@part%p,sum(h[l]*rhs[l] for l in range(2))%p)
 block=T2@(part[:,None]*z+sum(h[l]*H(l,lams[l]) for l in range(2)))%p
 res=[]
 for l in range(2):
  coords=Ui[l]@(h[l]*v2s[l]%p)%p
  res.append(int(coords[2]));block=(block-H(l,coords[:2]))%p
 q=proj(block)
 assert np.array_equal(q,arr(s['q'])) and res==s['residual']
 vec=np.array(list(np.outer(w,res).ravel()%p)+[(w[i]*q[j]-w[j]*q[i])%p for i in range(3) for j in range(i+1,3)])
 assert np.array_equal(vec,arr(s['wedge']))
 out.append(vec)
assert rank(out)==9
print('Single: 9 metric-rational poles, true residual lines/RHS/particular solutions/quotient correction, residue wedge rank9 PASS')
