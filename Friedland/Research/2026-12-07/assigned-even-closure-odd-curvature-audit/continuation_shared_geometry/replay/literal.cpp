#include <fstream>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
template<int P> int run(istream &in,int a,int m,int r){
 int cols=a*m*m, rows=r*(a+2*m);vector<vector<int>> M(rows,vector<int>(cols));int pos=0;
 for(int t=0;t<r;t++){
  vector<int>x(a),y(m),z(m);for(auto &v:x)in>>v;for(auto &v:y)in>>v;for(auto &v:z)in>>v;
  for(int i=0;i<a;i++,pos++)for(int j=0;j<m;j++)for(int k=0;k<m;k++)M[pos][(i*m+j)*m+k]=y[j]*z[k]%P;
  for(int j=0;j<m;j++,pos++)for(int i=0;i<a;i++)for(int k=0;k<m;k++)M[pos][(i*m+j)*m+k]=x[i]*z[k]%P;
  for(int k=0;k<m;k++,pos++)for(int i=0;i<a;i++)for(int j=0;j<m;j++)M[pos][(i*m+j)*m+k]=x[i]*y[j]%P;
 }
 vector<int>inv(P);inv[1]=1;for(int i=2;i<P;i++)inv[i]=P-(P/i)*inv[P%i]%P;
 int rank=0;for(int j=0;j<cols&&rank<rows;j++){
  int q=rank;while(q<rows&&!M[q][j])q++;if(q==rows)continue;swap(M[q],M[rank]);auto &v=M[rank];int b=inv[v[j]];for(int k=j;k<cols;k++)v[k]=v[k]*b%P;
  for(int i=rank+1;i<rows;i++){auto &w=M[i];if(!w[j])continue;int c=P-w[j];for(int k=j;k<cols;k++)w[k]=(w[k]+c*v[k])%P;}
  rank++;
 }
 cout<<"literal GF("<<P<<") "<<a<<"x"<<m<<"x"<<m<<" r="<<r<<" matrix="<<rows<<"x"<<cols<<" rank="<<rank<<"\n";return rank==cols?0:2;
}
int main(int argc,char**argv){if(argc!=2)return 1;ifstream in(argv[1]);int a,m,r,p;if(!(in>>a>>m>>r>>p))return 1;if(p==1009)return run<1009>(in,a,m,r);if(p==1013)return run<1013>(in,a,m,r);return 1;}
