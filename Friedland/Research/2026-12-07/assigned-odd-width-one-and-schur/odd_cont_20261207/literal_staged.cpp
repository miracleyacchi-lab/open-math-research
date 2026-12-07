// Literal original tangent equations, recorded in geometric stages.
// No interpolation formulas or compressed Schur equations are used.
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Row = std::vector<uint16_t>;
struct Point { std::vector<unsigned> x,y,z; };

template<unsigned P> int certify(std::istream &in, int a,int m,int r,int pure,int h,bool homogeneous) {
  const int n=a*m*m,W=m-h;
  std::vector<Point> pts(r);
  for(auto &f:pts) {
    f.x.resize(a); f.y.resize(m); f.z.resize(m);
    for(auto &v:f.x) in>>v;
    for(auto &v:f.y) in>>v;
    for(auto &v:f.z) in>>v;
    if(!in) throw std::runtime_error("truncated factor file");
    for(auto v:f.x) if(v>=P) throw std::runtime_error("bad coefficient");
    for(auto v:f.y) if(v>=P) throw std::runtime_error("bad coefficient");
    for(auto v:f.z) if(v>=P) throw std::runtime_error("bad coefficient");
  }
  std::vector<Row> piv(n); int rank=0,eq=0;
  auto add=[&](Row v) {
    ++eq;
    for(int c=0;c<n;++c) {
      if(!v[c]) continue;
      if(piv[c].empty()) {
        unsigned inv=1,b=v[c],e=P-2;
        while(e) { if(e&1) inv=inv*b%P; b=b*b%P; e>>=1; }
        for(int j=c;j<n;++j) v[j]=unsigned(v[j])*inv%P;
        piv[c]=std::move(v); ++rank; return;
      }
      unsigned f=v[c];
      for(int j=c+1;j<n;++j) {
        unsigned z=unsigned(v[j])+P-f*unsigned(piv[c][j])%P;
        if(z>=P) z-=P;
        v[j]=z;
      }
      v[c]=0;
    }
  };
  auto first=[&](const Point &f) {
    for(int i=0;i<a;++i) {
      Row v(n);
      for(int j=0;j<m;++j) for(int k=0;k<m;++k) v[(i*m+j)*m+k]=f.y[j]*f.z[k]%P;
      add(std::move(v));
    }
  };
  auto longarms=[&](const Point &f,int low,int high) {
    for(int j=low;j<high;++j) {
      Row v(n);
      for(int i=0;i<a;++i) for(int k=0;k<m;++k) v[(i*m+j)*m+k]=f.x[i]*f.z[k]%P;
      add(std::move(v));
    }
    for(int k=low;k<high;++k) {
      Row v(n);
      for(int i=0;i<a;++i) for(int j=0;j<m;++j) v[(i*m+j)*m+k]=f.x[i]*f.y[j]%P;
      add(std::move(v));
    }
  };
  auto report=[&](const std::string &stage,int block) {
    std::cout<<"{\"stage\":\""<<stage<<"\",\"block\":"<<block
             <<",\"rank\":"<<rank<<",\"corank\":"<<n-rank
             <<",\"equations\":"<<eq<<"}"<<std::endl;
  };
  for(int t=0;t<r;++t) { first(pts[t]); if(t<pure) longarms(pts[t],0,m); }
  report("partial",-1);
  if(homogeneous) {
    for(int i=0;i<a;++i) for(int j=W;j<m;++j) for(int k=W;k<m;++k) {
      Row v(n); v[(i*m+j)*m+k]=1; add(std::move(v));
    }
    report("core_zero",-1);
  } else {
    for(int t=pure;t<r;++t) longarms(pts[t],W,m);
    report("mixed_core",-1);
  }
  for(int b=0;b<W/2;++b) {
    for(int t=pure;t<r;++t) longarms(pts[t],2*b,2*b+2);
    report("mixed_head",b);
  }
  return rank==n?0:2;
}
int main(int argc,char **argv) {
  if(argc<2||argc>3) return 3;
  std::ifstream in(argv[1]); int a,m,r,p,pure,h;
  in>>a>>m>>r>>p>>pure>>h;
  if(!in||a<1||m<1||r<1||pure<0||pure>r||h<1||h>m||(m-h)%2||int64_t(a)*m*m>12000) return 4;
  const bool homogeneous=argc==3&&std::string(argv[2])=="homogeneous";
  if(p==1009) return certify<1009>(in,a,m,r,pure,h,homogeneous);
  if(p==1013) return certify<1013>(in,a,m,r,pure,h,homogeneous);
  return 5;
}
