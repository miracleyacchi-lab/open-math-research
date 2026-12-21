// Banded exact genuine tangent certificate, GF(1009). No floating point.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
constexpr U P=1009;
constexpr int CAP=3000;
static_assert(uint64_t(P)*P*(CAP+2)<(uint64_t(1)<<32));
U invs[P];
struct Gen {
    uint64_t z;
    U next(U modulus=P){z=z*48271%2147483647;return U(z%modulus);}
};
struct Mat {
    int m=0,n=0;
    vector<U> a;
    Mat()=default;
    Mat(int m_,int n_):m(m_),n(n_) {
        if(m<0 || n<0 || m>CAP || n>CAP) throw runtime_error("dimension cap");
        a.resize(size_t(m)*n);
    }
    U* operator[](int i){return a.data()+size_t(i)*n;}
    const U* operator[](int i)const{return a.data()+size_t(i)*n;}
    void reduce(){for(auto& t:a)t%=P;}
};
// Sum z += q*x; arrays do not overlap. q<=P-1, x already reduced.
inline void add(U* __restrict z,const U* __restrict x,U q,int n) {
    for(int j=0;j<n;j++)z[j]+=q*x[j];
}
Mat product(const Mat& A,const Mat& B,int row0=0){
    if(row0<0 || row0+A.n>B.m) throw runtime_error("product shape");
    Mat C(A.m,B.n);
    if(!B.n)return C;
    for(int i=0;i<A.m;i++)
        for(int k=0;k<A.n;k++)if(A[i][k])
            add(C[i],B[k+row0],A[i][k],B.n);
    C.reduce();return C;
}
const char* traceStage="pairs";
int traceLabel=0;
void traceMat(const char* key,const Mat& A){
    cerr<<"mat "<<key<<" "<<A.m<<" "<<A.n;
    for(U v:A.a)cerr<<" "<<v%P;
    cerr<<"\n";
}
Mat ker(Mat A){
    cerr<<"kernel "<<traceStage<<" "<<traceLabel<<"\n";
    traceMat("input",A);
    int m=A.m,n=A.n;
    vector<int> piv,fre;
    for(int j=0;j<n;j++){
        int b=int(piv.size()),i=b;
        while(i<m && A[i][j]%P==0)i++;
        if(i==m){fre.push_back(j);continue;}
        if(i!=b)swap_ranges(A[i]+j,A[i]+n,A[b]+j);
        U inv=invs[A[b][j]%P];
        cerr<<"pivot "<<b<<" "<<j<<" "<<i<<" "<<inv<<"\n";
        for(int t=j;t<n;t++)A[b][t]=(A[b][t]%P)*inv%P;
        for(int h=b+1;h<m;h++){
            U q=A[h][j]%P;
            if(q){
                cerr<<"elim "<<b<<" "<<j<<" "<<h<<" "<<q<<"\n";
                add(A[h]+j+1,A[b]+j+1,P-q,n-j-1);
            }
        }
        piv.push_back(j);
    }
    int d=int(fre.size());
    Mat N(n,d);
    if(!d){traceMat("basis",N);return N;}
    for(int j=0;j<d;j++)N[fre[j]][j]=1;
    for(int i=int(piv.size())-1;i>=0;i--){
        int j=piv[i];
        for(int t=j+1;t<n;t++)
            if(A[i][t])add(N[j],N[t],P-A[i][t],d);
        for(int t=0;t<d;t++)N[j][t]%=P;
    }
    traceMat("basis",N);
    return N;
}
int up(int a,int b){return (a+b-1)/b;}
int check(int a,int b,int c,int seed,int lag,int& peak){
    int L=a+b-2,r=up(a*b*c,L+c),E=a*b-r,f=E-L;
    if(f<=0 || L*(r-c)<c*f || lag<0 || lag>6*f)throw runtime_error("bad parameters");
    Gen g{uint64_t(seed)};
    Mat X(r,a),Y(r,b),pairs(r,a*b);
    for(int i=0;i<r;i++){
        X[i][0]=Y[i][0]=1;
        for(int u=1;u<a;u++)X[i][u]=g.next();
        for(int v=1;v<b;v++)Y[i][v]=g.next();
        for(int u=0;u<a;u++)for(int v=0;v<b;v++)
            pairs[i][u*b+v]=X[i][u]*Y[i][v]%P;
    }
    traceStage="pairs"; traceLabel=0;
    Mat N=ker(move(pairs));
    if(N.n!=E)return -1;
    auto arms=[&](int i){
        Mat C(L,E);
        for(int u=0;u<a;u++)for(int v=0;v<b;v++){
            const U* row=N[u*b+v];
            if(u)add(C[u-1],row,Y[i][v],E);
            if(v)add(C[a+v-2],row,X[i][u],E);
        }
        C.reduce();
        return C;
    };
    int nb=up(c*f,L),lo=0,hi=0,d=0;
    peak=0;
    vector<Mat> live(c);
    for(int j=0;j<nb;j++){
        int end=min(c,up((j+1)*L+lag,f));
        int nlo=j+1==nb?c:max(0,((j+1)*L-lag)/f);
        int D=d+(end-hi)*f;
        peak=max(peak,D);
        if(nlo>end || lo>=end)throw runtime_error("bad window");
        Mat V(E,D);
        for(int i=lo;i<end;i++){
            if(i>=hi){
                traceStage="slice"; traceLabel=i;
                live[i]=ker(arms(i));
                if(live[i].n!=f)return -2;
            }
            U q=1+g.next(P-1);
            int off=i<hi?0:d+(i-hi)*f;
            if(live[i].n)for(int t=0;t<E;t++)
                add(V[t]+off,live[i][t],q,live[i].n);
        }
        V.reduce();
        traceStage="window"; traceLabel=j;
        cerr<<"window "<<j<<" "<<lo<<" "<<hi<<" "<<end<<" "<<nlo<<" "<<d<<" "<<D<<"\n";
        Mat B=ker(product(arms(c+j),V));
        if(B.n+(c-end)*f>(nb-j-1)*L)return j;
        if(j+1==nb)return B.n?j:-3;
        for(int i=nlo;i<end;i++)
            live[i]=product(live[i],B,i<hi?0:d+(i-hi)*f);
        for(int i=lo;i<nlo;i++)live[i]=Mat();
        lo=nlo;hi=end;d=B.n;
    }
    throw runtime_error("missing terminal");
}
int main(int argc,char** argv){
    invs[1]=1;
    for(U i=2;i<P;i++)invs[i]=(P-P/i)*invs[P%i]%P;
    if(argc==2 && std::string(argv[1])=="--archived"){
        int a,b,c,seed,lag,peak=0;
        if(!(cin>>a>>b>>c>>seed>>lag))throw runtime_error("bad archive input");
        if(a<4 || a>b || b>=c || c>=(a-1)*(b-1) || b>100 || a*b>CAP)throw runtime_error("format");
        int L=a+b-2,E=a*b-up(a*b*c,L+c),f=E-L;
        if(check(a,b,c,seed,lag,peak)!=-3)throw runtime_error("archived certificate mismatch");
        cout<<a<<" "<<b<<" "<<c<<" "<<E<<" "<<seed<<" "<<lag<<" "<<peak<<" "<<c*f<<"\n";
        return 0;
    }
    int a,b,c,count=0;
    long long cols=0;
    while(cin>>a>>b>>c){
        if(a<4 || a>b || b>=c || c>=(a-1)*(b-1) || b>100 || a*b>CAP)throw runtime_error("format");
        int L=a+b-2,E=a*b-up(a*b*c,L+c),f=E-L,peak=0;
        bool ok=false;
        for(int seed=1;seed<=12;seed++){
            int lag=min(6*f,(f>=L-3?max(6,(f-L+9)/2):0)+(seed-1)*(f/4+1));
            int rc=check(a,b,c,seed,lag,peak);
            if(rc==-3){
                cout<<a<<" "<<b<<" "<<c<<" "<<E<<" "<<seed<<" "<<lag<<" "<<peak<<" "<<c*f<<"\n"<<flush;
                ok=true;count++;cols+=c*f;break;
            }
            if(argc>1)cerr<<"retry "<<a<<" "<<b<<" "<<c<<" "<<seed<<" "<<lag<<" at "<<rc<<"\n";
        }
        if(!ok)throw runtime_error("no certificate");
    }
    cerr<<"PASS "<<count<<" sum_columns "<<cols<<"\n";
}
