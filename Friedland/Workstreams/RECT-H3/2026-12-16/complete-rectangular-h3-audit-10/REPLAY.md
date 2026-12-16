# Independent replay of UPPER47

Run the C++ and Python files below. Python needs numpy; the finite-field verifier is exact, not a floating-point rank estimate. The raw manifest is generated on demand. The exact 47 marked group heights are from the frozen upper47.log (fc29f194675232a073a87817aef5ecbf99bffc40); they are checked, not rediscovered.

~~~sh
g++ -O3 -std=c++17 upper47_scalar.cpp -o upper47_scalar
./upper47_scalar manifest.raw > scalar.log
OPENBLAS_NUM_THREADS=1 python marked.py > marked.log
python manifest.py manifest.raw > manifest.log
~~~

Observed final output:
~~~text
intervals 1699694 triples 3108036 tails 5448
concentration 766540 888607
contact 37694 113966
divisible 53126 105907
higher 491688 1573118
marked 47 157
positive 347691 420833
tail-only 2908 0
concentration:1 526463
concentration:2 136311
concentration:3 78366
concentration:4 24219
concentration:5 1181
higher:5 320988
higher:6 151251
higher:7 17093
higher:8 2356
marked:5 26
marked:6 21
{"marked_records": 47, "systems": 117, "total_columns": 12456, "max_columns": 432, "retries": 2}
manifest 049b3ab534b9de87e917f76b491fe0fe3a942ea320ff11fe0b98e4f02259db6d rows 1699694 marked 47
~~~

## upper47_scalar.cpp

~~~cpp
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <fstream>
#include <sstream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std; using I=long long;
I floorq(I x,I y){assert(y>0); I q=x/y;return q-(x%y<0);}
I ceilq(I x,I y){return -floorq(-x,y);}
I pos(I x){return max(0LL,x);}
I root(I p,I q){I lo=0,hi=p/2;assert(hi*hi-p*hi+q<=0);while(lo<hi){I m=(lo+hi)/2;if(m*m-p*m+q<=0)hi=m;else lo=m+1;}return lo;}
I arm(I a,I b,I E,I H,I m){I B=b-1,d=ceilq(E,2*B),k=a/d;if(k<2||E/d<=B)return pos(m-B);I q=E/d,z=E%d;
 auto h=[&](I M,I u,I k){I p=u+k*M,Q=k*M*(u-B+M);I x=root(p,Q);assert(x<=u);return x;};
 auto cost=[&](I M){I x=h(M,q,k),y=z?h(M,q+1,k):0,l=a%d,T=(d-z)*x+z*y;if(l){I f=h(M,q,k+1)-x,g=z?h(M,q+1,k+1)-y:0;T+=max(f,g)*min(l,(g>=f?z:d-z))+min(f,g)*pos(l-(g>=f?z:d-z));}return T;};
 I lo=0,hi=min(m,B);while(lo<hi){I M=(lo+hi+1)/2;if(cost(M)<=H)lo=M;else hi=M-1;}return m-lo;}
I conc(I a,I b,I E,I c){I L=a+b-2,s=E/L,Y=E-s*L,kp=Y+s*(s-1),r=a*b-E;if(s<4||Y<=0||Y>=L-s*(s+1)||c<=L||2*kp>=c)return 0;I v=ceilq(c*Y,L),x=v*L-c*Y;assert(x>=0&&x<L&&v<=r-s*c);for(I m=1;m<=s+1;m++){I h=ceilq(v,m),last=v-m*(h-1),K=ceilq(m*L,kp),K0=ceilq(last*L-x,kp),N=r-K*s-m-kp-3;if((h-1)*K+K0<=c&&6*K+2*(kp/2)+1<c&&a>=3*s+m&&kp*s+9<=(a-s-m)*(b-s-m)&&N>=4*a-6&&N>m*L+2*a*K+b&&2*s*(L-2*s+1)-E>(K-2)*kp+K)return m;}return 0;}
I higher(I a,I b,I E,I c){I L=a+b-2,f=E-L,D=c-L;for(I k=3;k<=min(a-1,16LL);k++){if(b<=2*k-2||f<L||E>(k+1)*(b-1)||((k-1)*L-E)*D<L*L||k*(b-2*k+2)*L*f<(b-k+1)*E*E||f*D*L-L*L*L<(a+k-3)*(f*f-L*L))continue;for(I t=0;t<=a+k-2;t++){I d=ceilq(E-t,b-k);if(d<2)continue;I T=(b-k)/d;if(T<k)continue;I p=a-ceilq((a-1)*k-t,T);if(p<a&&p>=max({k,d+(d-1)*pos(k-d),t-k+1})&&k*(p-1)>=t)return k;}}return 0;}
bool contact(I a,I b,I E,I c){I r=a*b-E,L=a+b-2,D=c-L,sig=r*L-c*E,A=a-1,B=b-1,K=ceilq(E,B),emax=0;assert(r>=2*L&&sig>=0&&sig<L+c);while(emax+1<A&&(emax+1)*(A+B-emax-1)<=r-1)emax++;
 for(I m=1;m<L;m++){I w=L-m,del=pos(min(m,B)+K-2-B),H=min(E-1,floorq(r*m-1-sig-(m-del)*(E-w),D+del)),g=max(1LL,E-H-w);if(H<m)continue;I e=H*w/g+1,s=ceilq(H+e,m);if(s<=a&&e<a&&e*(a+b-e)<=r-s&&ceilq(H+e,s)<=b-s)continue;I n1=arm(a,b,E,H,m),n2=arm(b,a,E,H,m);if(n1>A||n2>B)continue;I t=min(m,ceilq(emax*g,L-m)-1);auto rank=[&](I x,I y){I i=min(t,x),j=min(t,y),u=i+j-t;return i*j-u*(u-1)/2;};if(t>0){I T=n1+n2<m?min(rank(n1,m-n1),rank(m-n2,n2)):rank(n1,n2),e1=t*(L-m)/g+1;if(e1<=emax&&e1<=T-H+m)continue;}return false;}return true;}
bool marked(I a,I b,I E,I c,I k){I L=a+b-2,r=a*b-E,D=c-L,K=ceilq(E,b-1),t=2;while(t<a&&t*(L-t+1)<E)t++;for(I w=1;w<L;w++){I B=L-w,lo=max(1LL,ceilq((r-E-D)*w+1,c-w)),ell=min(k,1+w/2);if(B<=b+1-K)lo=max(lo,ceilq((r-E-B)*w+1,D)-w);for(I g=lo;g<=E-L;g++){I p=w+g,loss=min(k*(k-1)*min(g-ceilq(g,t-1),pos(E-2*(L-1))),p*(k*(k-1)-ell*(ell-1)));if(k*B*g+pos(1+r*w-c*p)<=p*(E-p)+loss)return false;}}return true;}
int main(int argc,char**argv){ofstream mf;if(argc>1)mf.open(argv[1]);map<string,array<I,2>> counts;map<string,I> subs;I nt=0,ni=0,tail=0,direct=0;for(I a=25;a<=47;a++)for(I b=a;b<4*a;b++){I L=a+b-2,cap=(a-1)*(b-1)-1,first=2*L-5,last=min(cap,a*b*L/(3*b+1)-L);direct+=pos(last-first+1);vector<string> rows;
 for(I lo=first;lo<=last;){I E=a*b*L/(L+lo),r=a*b-E,top=min(last,r*L/E),hi=top,s=E/L,k=0;assert(E>3*b&&lo<=top&&E==a*b*L/(L+top));string gate;
 if(E==s*L||E>=(s+1)*(L-s))gate="positive";else if(r%a==0||(a%2==0&&r%(a/2)==0))gate="divisible";else{while(hi>=lo&&hi/gcd(r,hi)<=4)--hi;if(hi<lo)gate="tail-only";else if((k=conc(a,b,E,hi)))gate="concentration";else if((k=higher(a,b,E,lo)))gate="higher";else if(contact(a,b,E,hi))gate="contact";else{k=s==1?5:6;assert(marked(a,b,E,hi,k));gate="marked";cout<<"MARK "<<a<<' '<<b<<' '<<E<<' '<<hi<<' '<<k<<'\n';}}
 if(mf.is_open()){ostringstream ss;ss<<a<<','<<b<<','<<E<<','<<lo<<','<<top<<','<<hi<<','<<gate<<','<<k<<",0\n";rows.push_back(ss.str());}ni++;nt+=top-lo+1;tail+=top-hi;counts[gate][0]++;counts[gate][1]+=hi-lo+1;if(k)subs[gate+":"+to_string(k)]++;lo=top+1;}if(mf.is_open())for(auto it=rows.rbegin();it!=rows.rend();++it)mf<<*it;}
 assert(nt==direct);cout<<"intervals "<<ni<<" triples "<<nt<<" tails "<<tail<<'\n';for(auto [s,v]:counts)cout<<s<<' '<<v[0]<<' '<<v[1]<<'\n';for(auto [s,v]:subs)cout<<s<<' '<<v<<'\n';}
~~~

## marked.py

~~~python
import json, subprocess, tempfile, struct, itertools
from pathlib import Path
import numpy as np
P=1009
records=[[25,25,76,346,5,14,1,1],[25,25,77,341,5,14,1,2],[25,25,78,336,5,14,1,3],[25,25,79,331,5,14,1,4],[25,25,157,143,6,26,1,0],[25,25,160,139,6,26,4,0],[25,25,161,138,6,26,5,0],[25,25,162,137,6,26,6,0],[25,25,163,136,6,27,1,0],[25,25,164,134,6,27,2,0],[25,25,173,125,6,28,5,0],[25,25,179,119,6,29,5,0],[25,26,79,354,5,14,1,3],[25,26,80,349,5,14,1,4],[25,26,81,344,5,15,1,0],[25,26,83,334,5,15,1,2],[25,26,174,134,6,28,3,0],[25,26,182,126,6,29,4,0],[25,26,183,125,6,29,4,1],[25,27,82,361,5,15,1,0],[25,27,186,131,6,30,2,0],[25,27,187,130,6,30,2,1],[25,28,183,144,6,29,2,1],[25,28,184,143,6,29,2,2],[25,29,190,146,6,30,2,0],[25,29,191,145,6,30,2,1],[25,29,192,144,6,30,2,2],[25,29,194,142,6,30,2,4],[25,29,195,141,6,30,3,0],[26,26,79,377,5,14,1,3],[26,26,80,372,5,14,1,4],[26,26,81,367,5,15,1,0],[26,26,82,362,5,15,1,1],[26,26,172,146,6,28,2,0],[26,27,82,385,5,15,1,0],[26,27,83,380,5,15,1,1],[26,27,84,375,5,15,1,2],[26,28,85,393,5,15,1,2],[27,27,82,410,5,15,1,0],[27,27,83,404,5,15,1,1],[27,27,84,399,5,15,1,2],[27,27,85,393,5,15,1,3],[27,28,85,418,5,15,1,2],[27,28,86,412,5,15,1,3],[27,28,87,407,5,15,1,4],[29,30,93,476,5,16,1,3],[29,31,94,496,5,16,1,3]]
D=Path(__file__).resolve().parent

def null(A):
    A=np.array(A,dtype=np.int64,copy=True)%P
    m,n=A.shape; piv=[];r=0
    for j in range(n):
        k=np.flatnonzero(A[r:,j])
        if not len(k): continue
        k=r+k[0]; A[[r,k]]=A[[k,r]];A[r]=A[r]*pow(int(A[r,j]),-1,P)%P
        A[r+1:]=(A[r+1:]-A[r+1:,j,None]*A[r])%P
        piv.append(j);r+=1
        if r==m:break
    free=[j for j in range(n) if j not in piv]
    Z=np.zeros((len(free),n),dtype=np.int64)
    for i,j in enumerate(free):Z[i,j]=1
    for i in range(len(piv)-1,-1,-1):Z[:,piv[i]]=-(Z@A[i])%P
    return Z

def verify(A,exe):
    if A.shape[1]==0:return True
    with tempfile.NamedTemporaryFile() as f:
        f.write(struct.pack('<II',*A.shape));f.write(A.astype('<i4').tobytes());f.flush()
        return subprocess.run([str(exe),f.name],capture_output=True,text=True).returncode==0

def matrix(key,rng):
    a,k,n,H,s,m,G,t,same=key
    def group(w,h,j):
        N=a*w-h-j;X=rng.integers(P,size=(N,a),dtype=np.int64);Y=rng.integers(P,size=(N,w),dtype=np.int64)
        return X,Y,(X[:,:,None]*Y[:,None,:]).reshape(N,a*w)%P
    X,Y,R=group(n,H,s)
    U,V,T=(X,Y,R) if same else group(m,G,t)
    mark_s=np.eye(a*n,dtype=np.int64)[[0]] if s else np.zeros((0,a*n),dtype=np.int64)
    row_t=0 if same or not s else 1
    mark_t=np.eye(a*m,dtype=np.int64)[[row_t*m]] if t else np.zeros((0,a*m),dtype=np.int64)
    if t and not same and not s:
        row_t=1;mark_t=np.eye(a*m,dtype=np.int64)[[m]]
    if len(null(np.vstack([R,mark_s])))!=H:return None
    F=null(np.vstack([T,mark_t]));
    if len(F)!=G:return None
    F=F.reshape(G,a,m)
    Q=R.reshape(len(R),a,n)
    J=null(Q[:,k:,s:].reshape(len(R),(a-k)*(n-s)).T)
    d=k*n-H+s*(a-k-1)
    if len(J)!=d:return None
    eq=[]
    arm_x=np.einsum('li,gij->ljg',X,F)%P
    eq.append((J.T[:,None,:,None]*arm_x[:,:,None,:]).reshape(len(R)*m,d*G)%P)
    if same:
        arm_y=np.einsum('lj,gij->lig',Y,F)%P
        eq.append((J.T[:,None,:,None]*arm_y[:,:,None,:]).reshape(len(R)*a,d*G)%P)
    cells=[(i,j,i) for i in range(k) for j in range(s,n)]
    if s:cells.extend((i,0,0) for i in range(k,a))
    for i,j,v in cells:
        coeff=J@Q[:,i,j]%P
        eq.append((coeff[None,:,None]*F[:,v,:].T[:,None,:]).reshape(m,d*G)%P)
        if t and v==row_t:
            vals=F[:,[l for l in range(a) if l!=row_t],0].T
            eq.append((coeff[None,:,None]*vals[:,None,:]).reshape(a-1,d*G)%P)
    return np.vstack(eq) if d else np.zeros((0,0),dtype=np.int64)

if __name__=='__main__':
    expected=[];keys=set()
    for a,b,E,c,k,H,q,v in records:
        r=a*b-E;L=a+b-2;u=b-4*k
        assert a>=25 and a<=b<4*a and 2*L-5<=c<(a-1)*(b-1) and E>3*b
        assert E==a*b*L//(L+c) and 0<=v<u and 1<=q<=q+(v>0)<=k and 1<=H<=4*k+a-k-1
        types=[((4,H,1),k),((1,q,0),u-v)]+([((1,q+1,0),v)] if v else [])
        assert sum(t[0]*j for t,j in types)==b and sum(t[1]*j for t,j in types)==E and sum(t[2]*j for t,j in types)==k
        for (A,i),(B,j) in itertools.product(types,repeat=2):
            assert i>0 and j>0
            for same in ([0] if A!=B else ([0,1] if i>1 else [1])):keys.add((a,k,*A,*B,same))
        expected.append((a,b,E,c,k))
    actual=[tuple(map(int,line.split()[1:])) for line in (D/'scalar.log').read_text().splitlines() if line.startswith('MARK ')]
    assert sorted(expected)==sorted(actual) and len(keys)==117
    exe=D/'rank_fast';subprocess.run(['g++','-O3','-std=c++17',str(D/'rank_fast.cpp'),'-o',str(exe)],check=True)
    total=0;peak=0;retries=0
    for idx,key in enumerate(sorted(keys)):
        for attempt in range(1,9):
            seed=2612161000+idx*17+attempt;A=matrix(key,np.random.default_rng(seed))
            if A is not None and verify(A,exe):break
        else:raise RuntimeError(key)
        cols=A.shape[1];total+=cols;peak=max(peak,cols);retries+=attempt-1
        print(json.dumps(dict(key=key,seed=seed,rows=A.shape[0],cols=cols,rank=cols,attempt=attempt)),flush=True)
    print(json.dumps(dict(marked_records=len(records),systems=len(keys),total_columns=total,max_columns=peak,retries=retries)),flush=True)
~~~

## rank_fast.cpp

~~~cpp
#include <iostream>
#include <fstream>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std; constexpr int P=1009;
int inv(int a){int x=1;for(int e=P-2;e;e>>=1,a=a*a%P)if(e&1)x=x*a%P;return x;}
int main(int argc,char**argv){if(argc!=2)return 1;ifstream f(argv[1],ios::binary);uint32_t h,w;f.read((char*)&h,4);f.read((char*)&w,4);if(!f||!h||!w)return 2;vector<vector<int>> A(h,vector<int>(w));for(auto& row:A)f.read((char*)row.data(),w*4);if(!f)return 3;unsigned r=0;for(unsigned j=0;j<w&&r<h;j++){unsigned k=r;while(k<h&&!A[k][j])k++;if(k==h)continue;swap(A[k],A[r]);auto &p=A[r];int z=inv(p[j]);for(unsigned q=j;q<w;q++)p[q]=p[q]*z%P;for(unsigned i=r+1;i<h;i++){auto &a=A[i];int c=a[j];if(!c)continue;a[j]=0;for(unsigned q=j+1;q<w;q++)a[q]=(a[q]+P*P-c*p[q])%P;}r++;}cout<<r<<"/"<<w<<" rows="<<h<<"\n";return r==w?0:4;}
~~~

## manifest.py

~~~python
import hashlib,sys
from marked import records
H={(a,b,E,c,k):h for a,b,E,c,k,h,q,v in records}
used=set(); sha=hashlib.sha256(); count=0
for line in open(sys.argv[1], 'rb'):
    if b',marked,' in line:
        a,b,E,lo,top,c,g,k,p=line.decode().strip().split(',')
        key=tuple(map(int,(a,b,E,c,k)));h=H[key];used.add(key)
        line=line.rsplit(b',',1)[0]+b','+str(h).encode()+b'\n'
    sha.update(line);count+=1
assert len(used)==47 and count==1699694
assert sha.hexdigest()=='049b3ab534b9de87e917f76b491fe0fe3a942ea320ff11fe0b98e4f02259db6d'
print('manifest',sha.hexdigest(),'rows',count,'marked',len(used))
~~~
