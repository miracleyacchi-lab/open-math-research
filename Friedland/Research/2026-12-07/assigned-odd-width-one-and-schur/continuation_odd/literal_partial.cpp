// Literal partial tangent map: full arms for the first pure points; only
// first-factor arms for the remaining core marks. No reduced equations.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using Row = std::vector<uint16_t>;

// Independent rightmost-pivot elimination. No compressed-system code is used.
template<unsigned P> int certify(std::istream &in, int a, int m, int r, int pure) {
    const int n = a*m*m;
    std::vector<Row> pivots(n);
    int rank = 0, equations = 0;
    auto add = [&](Row v) {
        ++equations;
        for (int c=n-1; c>=0; --c) {
            if (!v[c]) continue;
            if (pivots[c].empty()) {
                unsigned u=1, base=v[c], power=P-2;
                while (power) { if(power&1) u=u*base%P; base=base*base%P; power>>=1; }
                for(int j=0;j<=c;++j) v[j]=unsigned(v[j])*u%P;
                v.resize(c+1); pivots[c]=std::move(v); ++rank;
                return;
            }
            const unsigned f=v[c]; const auto &b=pivots[c];
            for(int j=0;j<c;++j) {
                unsigned z=unsigned(v[j])+P-f*unsigned(b[j])%P;
                if(z>=P) z-=P;
                v[j]=z;
            }
            v[c]=0;
        }
    };
    std::vector<unsigned> x(a),y(m),z(m);
    for(int t=0;t<r;++t) {
        for(auto &v:x) in>>v;
        for(auto &v:y) in>>v;
        for(auto &v:z) in>>v;
        if(!in) throw std::runtime_error("Truncated factor input");
        for(auto v:x) if(v>=P) throw std::runtime_error("Bad coefficient");
        for(auto v:y) if(v>=P) throw std::runtime_error("Bad coefficient");
        for(auto v:z) if(v>=P) throw std::runtime_error("Bad coefficient");
        for(int i=0;i<a;++i) {
            Row v(n);
            for(int j=0;j<m;++j) for(int k=0;k<m;++k) v[(i*m+j)*m+k]=y[j]*z[k]%P;
            add(std::move(v));
        }
        if(t>=pure) continue;
        for(int j=0;j<m;++j) {
            Row v(n);
            for(int i=0;i<a;++i) for(int k=0;k<m;++k) v[(i*m+j)*m+k]=x[i]*z[k]%P;
            add(std::move(v));
        }
        for(int k=0;k<m;++k) {
            Row v(n);
            for(int i=0;i<a;++i) for(int j=0;j<m;++j) v[(i*m+j)*m+k]=x[i]*y[j]%P;
            add(std::move(v));
        }
    }
    std::cout<<"LITERAL_PARTIAL_JACOBIAN p="<<P<<" a="<<a<<" m="<<m<<" r="<<r
             <<" rows="<<n<<" columns="<<equations<<" rank="<<rank
             <<" corank="<<n-rank<<std::endl;
    return rank==n ? 0 : 2;
}
int main(int argc,char **argv) {
    if(argc!=2) return 3;
    std::ifstream in(argv[1]); int a,m,r,p,pure; in>>a>>m>>r>>p>>pure;
    if(!in||a<1||m<1||r<1||int64_t(a)*m*m>10000) return 4;
    if(p==1009) return certify<1009>(in,a,m,r,pure);
    if(p==1013) return certify<1013>(in,a,m,r,pure);
    return 5;
}
