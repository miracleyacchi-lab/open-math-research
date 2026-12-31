#!/usr/bin/env python3
from pathlib import Path
import sys, hashlib
assert len(sys.argv)==3
src, dst = map(Path,sys.argv[1:])
raw=src.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='daf73bab8161eefc69d76ebf025ea507fd848a3a080ef0c9986c14b6c08b21a6'
s=raw.decode('utf-8')
def rep(a,b):
    global s
    assert s.count(a)==1, a
    s=s.replace(a,b,1)
rep('#include <algorithm>', '#include <algorithm>\n#include <cstdlib>\n#include <limits>\n#include <string>')
rep('M ker(M A,int n,int expected){','M ker(M A,int n,int expected,V *captured=nullptr){')
rep(' int r=rankV(A,n,pivot,used);if(n-r!=expected)throw 1;',' int r=rankV(A,n,pivot,used);if(n-r!=expected)throw 1;\n if(captured) *captured=pivot;')
rep('int a,b,c,r,E;',r'''int a,b,c,r,E;

static void out(int v){cout<<v;}
template<class T> static void out(const vector<T>& v){
 cout<<'[';
 for(size_t j=0;j<v.size();j++){if(j)cout<<',';out(v[j]);}
 cout<<']';
}
template<class T> static void field(const char* n,const T& v,bool first=false){
 if(!first)cout<<',';
 cout<<'"'<<n<<"\":";out(v);
}
static M selectRows(const M&A,const V&p){
 M R;for(int j:p){assert(0<=j&&j<int(A.size()));R.push_back(A[j]);}return R;
}
static M selectCols(const M&A,const V&p){return trans(selectRows(trans(A),p));}
static M labels(const M&A,const V&idx){return selectRows(A,idx);}
static V complement(int n,const V&p){
 V r;
 for(int j=0;j<n;j++)if(find(p.begin(),p.end(),j)==p.end())r.push_back(j);
 return r;
}
static void dump98(int seed,const M&Y,const M&Z,const M&vel,
 const V&M0,const V&K,const V&ell,const V&X,const V&d,
 const vector<V>&ids,const vector<V>&outside,
 const vector<M>&Yg,const vector<M>&Zg,const vector<M>&U,const vector<M>&W,
 const vector<V>&PY,const vector<V>&PZ,const vector<V>&PF,const vector<V>&PO,
 const vector<M>&RawP,const vector<M>&RawQ,const vector<M>&RawF,const vector<M>&RawO,
 const M&Jraw,const V&used){
 assert(a==13&&b==13&&c==33&&r==98&&E==71&&seed==1);
 const M Jact=trans(Jraw);
 assert(Jact.size()==195 && Jact[0].size()==204 && used.size()==195);
 vector<M> iy(a),iz(a),if0(a),io(a),iA(a);
 vector<V> fY(a),fZ(a),fF(a),fO(a),ap(a),af(a);
 for(int g=0;g<a;g++){
  int i=(g+a-1)%a;
  assert(X[g]>0);
  M aY=trans(labels(Y,ids[g]));
  V zlab=ids[g];zlab.insert(zlab.end(),ids[i].begin(),ids[i].end());
  M aZ=trans(labels(Z,zlab));
  assert(int(PY[g].size())==M0[g] && int(PZ[g].size())==M0[g]+M0[i]);
  iy[g]=rightInv(selectRows(aY,PY[g]));
  iz[g]=rightInv(selectRows(aZ,PZ[g]));
  fY[g]=complement(b,PY[g]);fZ[g]=complement(c,PZ[g]);
  assert(int(PF[i].size())==K[g]);
  if0[i]=rightInv(selectCols(RawF[i],PF[i]));
  fF[i]=complement(M0[i],PF[i]);
  M oact=trans(RawO[g]);assert(int(PO[g].size())==int(outside[g].size()));
  io[g]=rightInv(selectRows(oact,PO[g]));fO[g]=complement(K[g]*ell[g],PO[g]);
  ap[i]=ids[g];
  for(int j:PF[i])ap[i].push_back(ids[i][j]);
  for(int j:fF[i])af[i].push_back(ids[i][j]);
  assert(int(ap[i].size())==b && int(af[i].size())==d[i]);
  iA[i]=rightInv(trans(labels(Y,ap[i])));
 }
 const M iJ=rightInv(selectCols(Jact,used));
 cout<<'{';field("params",V{a,b,c,r,E,seed},true);
 field("M",M0);field("K",K);field("ell",ell);field("X",X);field("d",d);
 field("Y",Y);field("Z",Z);field("vel",vel);field("ids",ids);field("outside",outside);
 field("P",RawP);field("Q",RawQ);field("F",RawF);field("Otranspose",RawO);
 field("projY",Yg);field("projZ",Zg);field("U",U);field("Wtranspose",W);
 field("pivotY",PY);field("freeY",fY);field("invY",iy);
 field("pivotZ",PZ);field("freeZ",fZ);field("invZ",iz);
 field("pivotF",PF);field("freeF",fF);field("invF",if0);
 field("pivotO",PO);field("freeO",fO);field("invO",io);
 field("combinedPivotLabels",ap);field("combinedFreeLabels",af);field("invCombinedY",iA);
 field("Jtranspose",Jraw);field("selectedJColumns",used);field("invJ",iJ);
 cout<<"}\n";
}
''')
rep(' vector<M> Yg(a),Zg(a),U(a),W(a),Oker(a),Gi(a),Ci(a);',
    ' vector<M> Yg(a),Zg(a),U(a),W(a),Oker(a),Gi(a),Ci(a);\n vector<V> PY(a),PZ(a),PF(a),PO(a);\n vector<M> RawP(a),RawQ(a),RawF(a),RawO(a);')
rep('  M p=ker(A,b,K[g]),q=ker(B,c,ell[g]);',
    '  M p=ker(A,b,K[g],&PY[g]),q=ker(B,c,ell[g],&PZ[g]);\n  RawP[g]=p;RawQ[g]=q;')
rep('  F=trans(F); W[i]=ker(F,M0[i],d[i]);',
    '  F=trans(F); RawF[i]=F;W[i]=ker(F,M0[i],d[i],&PF[i]);')
rep('  if(X[g]>0)U[g]=ker(O,K[g]*ell[g],X[g]);',
    '  assert(X[g]>0);RawO[g]=O;\n  if(X[g]>0)U[g]=ker(O,K[g]*ell[g],X[g],&PO[g]);')
rep(' V piv,used;\n int rank=rankV(J,rows,piv,used);',
    ' M Jraw=J;\n V piv,used;\n int rank=rankV(J,rows,piv,used);')
rep(" cout<<a<<','<<b<<','<<c<<','<<r<<','<<E<<','<<seed<<','<<rows<<','<<cols<<','<<rank<<endl;",
    ' dump98(seed,Y,Z,vel,M0,K,ell,X,d,ids,outside,Yg,Zg,U,W,PY,PZ,PF,PO,RawP,RawQ,RawF,RawO,Jraw,used);')
assert s.count('int main(){')==1
s=s.split('int main(){',1)[0]+r'''int main(){
 static_assert(numeric_limits<unsigned int>::digits==32,"exact original LCG");
 const char* gate=getenv("H3_R98_S4_EXTRACT_APPROVED");
 if(!gate||string(gate)!="1"){cerr<<"explicit parent approval required\n";return 2;}
 a=13;b=13;c=33;r=98;E=71;
 for(int i=1;i<P;i++){
  for(int j=1;j<P;j++)if(i*j%P==1){inv[i]=j;break;}
  assert(inv[i]);
 }
 try { return attempt(1)==1 ? 0:3; }
 catch(int failure){cerr<<"original r98 attempt1 failure "<<failure<<"\n";return 4;}
}
'''
assert not dst.exists()
dst.write_text(s,encoding='utf-8')
print(hashlib.sha256(s.encode()).hexdigest(),len(s.encode()))
