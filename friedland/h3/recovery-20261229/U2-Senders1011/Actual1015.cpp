// Reproducible finite-field certificates for four concrete tensor formats.
// No floating point. All vector spaces are over the prime field of order P.
// c++ -std=c++17 -O3 -Wall -Wextra -Werror Actual1015.cpp -o actual && ./actual
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <utility>
using std::vector;
constexpr int P=10007;
void need(bool h){ if(!h) throw std::runtime_error("verification failed"); }
int inverse(int x){
    need(x>0 && x<P);
    int y=1;
    for(int e=P-2;e>0;e/=2,x=x*x%P)if(e&1)y=y*x%P;
    return y;
}
struct Matrix {
    int n,m;
    vector<int> z;
    Matrix(int n_=0,int m_=0):n(n_),m(m_),z(n_*m_,0){}
    int* operator[](int i){return z.data()+i*m;}
    const int* operator[](int i)const{return z.data()+i*m;}
    Matrix trans() const {
        Matrix b(m,n);
        for(int i=0;i<n;i++)for(int j=0;j<m;j++) b[j][i]=(*this)[i][j];
        return b;
    }
    void add(int i,int j,const Matrix& b,int t=1){
        need(i>=0 && j>=0 && i+b.n<=n && j+b.m<=m);
        for(int u=0;u<b.n;u++)for(int v=0;v<b.m;v++)
            (*this)[i+u][j+v]=((*this)[i+u][j+v]+t*b[u][v])%P;
    }
    Matrix rows(int i,int k)const{
        need(i>=0&&i+k<=n);
        Matrix b(k,m);
        std::copy(z.begin()+i*m,z.begin()+(i+k)*m,b.z.begin());
        return b;
    }
};
Matrix operator*(const Matrix& a,const Matrix& b){
    need(a.m==b.n);
    auto bt=b.trans(); Matrix c(a.n,b.m);
    for(int i=0;i<a.n;i++)for(int j=0;j<b.m;j++){
        long long r=0;
        for(int k=0;k<a.m;k++)r+=a[i][k]*bt[j][k];
        c[i][j]=int(r%P);
    }
    return c;
}
// Each non-pivot variable is set to its canonical basis column.
Matrix kernel(Matrix a){
    int h=0;
    vector<int> pivot,free;
    for(int j=0;j<a.m;j++){
        int i=h;
        while(i<a.n&&!a[i][j])++i;
        if(i==a.n){free.push_back(j);continue;}
        if(i!=h)std::swap_ranges(a[i],a[i]+a.m,a[h]);
        int c=inverse(a[h][j]);
        for(int k=j;k<a.m;k++) a[h][k]=a[h][k]*c%P;
        for(int l=h+1;l<a.n;l++) if(int v=a[l][j])
            for(int k=j;k<a.m;k++)a[l][k]=(a[l][k]+(P-v)*a[h][k])%P;
        pivot.push_back(j);++h;
    }
    Matrix b(a.m,int(free.size()));
    for(int u=0;u<b.m;u++){
        b[free[u]][u]=1;
        for(int i=h-1;i>=0;i--){
            long long v=a[i][free[u]];
            for(int f=i+1;f<h;f++)v+=a[i][pivot[f]]*b[pivot[f]][u];
            b[pivot[i]][u]=(P-int(v%P))%P;
        }
    }
    return b;
}
struct RNG{
    uint32_t state;
    int next(){state=1664525u*state+1013904223u;return (state>>8)%P;}
    void fill(Matrix& a){for(int& x:a.z)x=next();}
};
void check(int a,int b,int c,int R,int p,int k,int seed){
    need(4<=a&&a<=b&&b<c&&c<(a-1)*(b-1));
    need(R==(1LL*a*b*c+a+b+c-3)/(a+b+c-2));
    const int E=a*b-R,d=E-a-b+2,h=R-c;
    need(d>0&&h>0);
    const int m=E/d,s=E%d,x=R-h*m,y=h-(p+1)*x,w=d-(p+1)*s,r=s-k*w;
    const int free=x-k*y;
    need(m>=1&&x>0&&y>0&&w>0&&r>0&&free>0);
    need(x*(m+1)+(p*x+y)*m==R&&free*w<=y*r);
    std::cout<<a<<" "<<b<<" "<<c<<" R="<<R<<" seed="<<seed<<" E="<<E<<" d="<<d<<" m="<<m<<" s="<<s<<" x="<<x<<" y="<<y<<std::endl;
    RNG gen{uint32_t(seed)};Matrix X(R,a),Y(R,b),A(R,a*b);
    gen.fill(X);gen.fill(Y);
    for(int l=0;l<R;l++)for(int i=0;i<a;i++)for(int j=0;j<b;j++)A[l][i*b+j]=X[l][i]*Y[l][j]%P;
    auto V=kernel(A);need(V.m==E);
    // The block for each mark is the kernel of F y_l=0 and x_l^T F=0
    // inside the common space x_i^T F y_i=0 for all i.
    auto bank=[&](int start,int width){
        need(start>=0&&start+width<=R);
        Matrix M(E,width*d);
        for(int l=start;l<start+width;l++){
            Matrix T(a+b,E);
            for(int i=0;i<a;i++)for(int j=0;j<b;j++)for(int q=0;q<E;q++){
                T[i][q]=(T[i][q]+Y[l][j]*V[i*b+j][q])%P;
                T[a+j][q]=(T[a+j][q]+X[l][i]*V[i*b+j][q])%P;
            }
            auto B=kernel(T);need(B.m==d);M.add(0,(l-start)*d,B);
        }
        return M;
    };
    int mark=0;
    vector<vector<Matrix>> f;
    for(int i=0;i<x;i++){
        auto B=bank(mark,m+1);mark+=m+1;
        auto U=kernel(B);need(U.m==d-s);
        vector<Matrix> vs;
        for(int j=0;j<=m;j++)vs.push_back(B.trans().rows(j*d,d).trans()*U.rows(j*d,d));
        for(int j=0;j<p;j++){
            auto C=bank(mark,m);mark+=m;
            auto D=kernel(C.trans()).trans();need(D.n==s);
            auto K=kernel(D*vs[0]);need(K.m==d-s-(j+1)*s);
            for(auto& u:vs)u=u*K;
        }
        need(vs[0].m==w); f.push_back(std::move(vs));
    }
    Matrix last(y*r,free*w);
    for(int j=0;j<y;j++){
        auto C=bank(mark,m);mark+=m;
        Matrix J(E,m*d+k*w);J.add(0,0,C);
        for(int l=0;l<k;l++)J.add(0,m*d+l*w,f[j*k+l][0]);
        auto Q=kernel(J.trans()).trans();need(Q.n==r);
        for(int i=0;i<free;i++){
            Matrix Z(E,w);
            for(int t=0;t<=m;t++)Z.add(0,0,f[y*k+i][t],gen.next());
            last.add(j*r,i*w,Q*Z);
        }
    }
    need(mark==R);
    auto K=kernel(last);need(K.m==0);
    std::cout<<"radial_rank="<<R<<" normal_dim="<<d<<" marks="<<mark<<" private_rows="<<p*x<<" private_senders="<<k*y<<" final="<<last.n<<"x"<<last.m<<" rank="<<last.m<<" kernel_dim=0"<<std::endl;
}
int main(){
    for(int i=2;i*i<=P;i++)need(P%i!=0);
    std::cout<<"prime="<<P<<std::endl;
    check(5,137,463,526,1,1,1);
    check(5,136,463,523,0,0,1);
    check(5,104,331,393,0,0,1);
    check(5,100,290,369,0,0,1);
}
