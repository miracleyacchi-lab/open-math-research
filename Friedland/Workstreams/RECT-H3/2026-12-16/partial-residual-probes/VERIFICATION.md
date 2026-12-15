# Verification, 2026-12-16 JST
Proof: 9c6c4aaee3cd2dcf8898202a9f93fa68ca9215c7. Fixed prior dependency dd22d63de4d96b2177d0fb7942e344a96849d4bb. The initial slow NumPy literal test of 12x18x77 was replaced by a completed exact C++ elimination. No test is a premise of the general proof.
```
TOTAL 124 base 40 local 0 closed 0
NEW 10 15 48 r=102 E=48 S=42
 B=5 e=16 M=68 cs 5:8 5:8 (three identical blocks)
NEW 12 13 39 r=99 E=57 S=54
 B=8 e=35 (previous mixed construction, reconstructed in PROOF)
 B=5 e=22 M=61 cs 9:12 2:5 1:5
NEW 12 18 77 r=159 E=57 S=63
 B=6 e=19 M=106 cs 10:14 2:5 (three identical blocks)
TOTAL 1019 base 259 local 12 closed 3
group rank lower bound: 120/120
local coordinate 5 48 auxiliary rank 496 / 496 regular labels 66 probes 2 load range 4 5
local actual 5 48 auxiliary rank 496 / 496 regular labels 66 probes 2 load range 4 5
local coordinate 6 77 auxiliary rank 784 / 784 regular labels 105 probes 1 load range 5 6
local actual 6 77 auxiliary rank 784 / 784 regular labels 105 probes 1 load range 5 6
local coordinate 5 39 auxiliary rank 437 / 437 regular labels 60 probes 1 load range 3 5
local actual 5 39 auxiliary rank 437 / 437 regular labels 60 probes 1 load range 3 5
unequal-prefix donor specialization: 20/20
whole-tensor block 10 15 48 B 5 rank 768 / 768
whole-tensor block 10 15 48 B 5 rank 768 / 768
whole-tensor block 10 15 48 B 5 rank 768 / 768
whole-tensor quotient 10 15 48 2304 / 2304
whole-tensor block 12 13 39 B 8 rank 1365 / 1365
whole-tensor block 12 13 39 B 5 rank 858 / 858
whole-tensor quotient 12 13 39 2223 / 2223
whole fast block 12 18 77 6 1463/1463 rows=1590
whole fast block 12 18 77 6 1463/1463 rows=1590
whole fast block 12 18 77 6 1463/1463 rows=1590
whole fast quotient 4389 / 4389
```
The exact executed complete source and logs are preserved in the local ZIP (check.py, old_helpers.py, scan.cpp, old/scan_lib.cpp, old/baseline.cpp, rank_fast.cpp, whole_fast.py). Below is the central homogeneous probe test from check.py; rand, rank and null use ordinary exact modular elimination over F1009, null returning row basis. The assembled excerpt is not a separately executed script.
```python
def group_trial(B,d,h,rho,m):
    v=d*h-rho
    Pus=[rand(d,B) for _ in range(m)]
    assert all(rank(Pu)==d for Pu in Pus)
    Y,Z=rand(v,B),rand(v,h);z=rand(h)
    ims=[]
    for Pu in Pus:
        R=(Y@Pu.T%P)[:,:,None]*Z[:,None,:]%P
        ker=null(R.reshape(v,d*h)).reshape(rho,d,h)
        assert len(ker)==rho
        im=np.einsum('rdh,h,db->rb',ker,z,Pu)%P
        assert rank(im)==rho
        ims.append(im)
    assert rank(np.concatenate(ims))>=min(m*rho,B-d+rho)
```
Exact C++ forward elimination, rank_fast.cpp:
```cpp
#include <iostream>
#include <fstream>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std; constexpr int P=1009;
int inv(int a){int x=1;for(int e=P-2;e;e>>=1,a=a*a%P)if(e&1)x=x*a%P;return x;}
int main(int argc,char**argv){if(argc!=2)return 1;ifstream f(argv[1],ios::binary);uint32_t h,w;f.read((char*)&h,4);f.read((char*)&w,4);if(!f||!h||!w)return 2;vector<vector<int>> A(h,vector<int>(w));for(auto& row:A)f.read((char*)row.data(),w*4);if(!f)return 3;unsigned r=0;for(unsigned j=0;j<w&&r<h;j++){unsigned k=r;while(k<h&&!A[k][j])k++;if(k==h)continue;swap(A[k],A[r]);auto &p=A[r];int z=inv(p[j]);for(unsigned q=j;q<w;q++)p[q]=p[q]*z%P;for(unsigned i=r+1;i<h;i++){auto &a=A[i];int c=a[j];if(!c)continue;a[j]=0;for(unsigned q=j+1;q<w;q++)a[q]=(a[q]+P*P-c*p[q])%P;}r++;}cout<<r<<"/"<<w<<" rows="<<h<<"\n";return r==w?0:4;}
```
whole_fast.py:
```python
from old_helpers import rand, null, P
import numpy as np, subprocess, tempfile, struct
a,b,c=12,18,77
r=(a*b*c+a+b+c-3)//(a+b+c-2)
blocks=[(6,19)]*3;ns=[a*B-e for B,e in blocks];assert sum(ns)==r
x=rand(r,a);z=rand(r,c);start=0;tot=0
for B,e in blocks:
    n=a*B-e;ii=slice(start,start+n);y=rand(n,B); W=null((x[ii,:,None]*y[:,None,:]).reshape(n,a*B)).reshape(e,a,B)
    left=np.einsum('ra,eab->rbe',x,W)%P;left=(left[:,:,:,None]*z[:,None,None,:]).reshape(r*B,e*c)%P
    right=np.einsum('nb,eab->nae',y,W)%P;right=(right[:,:,:,None]*z[ii,None,None,:]).reshape(n*a,e*c)%P
    A=np.vstack([left,right]).astype('<i4')
    with tempfile.NamedTemporaryFile() as f:
        f.write(struct.pack('<II',*A.shape)); f.write(A.tobytes());f.flush();result=subprocess.check_output(['./rank_fast',f.name],text=True)
    print('whole fast block',a,b,c,B,result.strip(),flush=True);tot+=e*c;start+=n
print('whole fast quotient',tot,'/',(a*b-r)*c,flush=True)
```
The literal checks retain common x,z for every block. The arithmetic comparison uses only prior individual mixed and internal-donor gates, balanced dimensions and restricted cluster layouts. No assertion of global novelty, no proof of arbitrary global budget, no independent third-party audit or formal checker.
