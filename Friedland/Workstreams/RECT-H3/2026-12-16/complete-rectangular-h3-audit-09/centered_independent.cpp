// Exact replay of CENTERED at 58927f7, independent C++ implementation.
#include <bits/stdc++.h>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;using boost::multiprecision::cpp_int;
using ll=long long;
struct Packet{vector<int> A,B;int q;cpp_int mask;};
map<array<int,5>,Packet> cache;
const Packet& packet(int M,int d,int Kp,int Ks,int y){
 array<int,5> key={M,d,Kp,Ks,y};auto it=cache.find(key);if(it!=cache.end())return it->second;
 int q=min(d,M-d-1);if(q==d-1 && y%2)q--;int k=M-q;
 assert(0<=q&&q<=d&&d<k&&0<=y&&y<=M*d);
 vector<int> w(M),selected(M); // weights derived as later evaluations + diagonal multiplicity
 for(int j=0;j<d;j++)w[j]=(k-1-j)+(d-j);
 for(int j=0;j<q;j++)w[k+j]=(q-1-j)+(d-j);
 assert(accumulate(w.begin(),w.end(),0)==M*d);
 vector<pair<int,int>> tokens;int rem=y;
 for(int j=0;j<M;j++)if(w[j]){if(min(Kp,Ks)<=d && (j==0||j==k)){if(Kp<=d){selected[j]=1;rem-=w[j];}}else tokens.emplace_back(w[j],j);}
 assert(rem>=0);sort(tokens.begin(),tokens.end());
 // First-introduction DP: keep the indices of newly reachable sums; discard above target.
 cpp_int R=1, cap=(cpp_int(1)<<(rem+1))-1;vector<cpp_int> introduced;
 for(auto [weight,j]:tokens){cpp_int shifted=(R<<weight)&cap;cpp_int N=shifted^(shifted&R);introduced.push_back(N);R|=N;}
 assert(boost::multiprecision::bit_test(R,rem));
 for(int i=int(tokens.size())-1;i>=0;i--)if(boost::multiprecision::bit_test(introduced[i],rem)){selected[tokens[i].second]=1;rem-=tokens[i].first;}
 assert(rem==0);
 Packet out;out.q=q;int prefix=0,sy=0;
 for(int v=0;v<M;v++){
  if(v==k)prefix=0;
  int z=prefix+(v<k?max(d-v,0):d-(v-k))*selected[v];
  assert(z>=0&&z<=d);sy+=z;out.A.push_back(d+1-z);out.B.push_back(1+z);
  if(v<d||v>=k)prefix+=selected[v];if(selected[v])boost::multiprecision::bit_set(out.mask,v);
 }
 assert(sy==y);sort(out.A.begin(),out.A.end());sort(out.B.begin(),out.B.end());
 return cache.emplace(key,move(out)).first->second;
}
int main(int argc,char**argv){
 assert(argc==2);ofstream cert(argv[1]);assert(cert.good());
 ll total=0,canonical=0,paired=0,tight=0,vertices=0;int min_shift=INT_MAX,min_slot=INT_MAX;
 for(int a=25;a<=47;a++){cache.clear();for(int b=a;b<4*a;b++){
 int L=a+b-2,lo=0,hi=L;while(lo+1<hi){int m=(lo+hi)/2;if(m*(m+a+3)<=2*(a-7)*L)lo=m;else hi=m;}
 assert(lo*(lo+a+3)<=2*(a-7)*L&&hi*(hi+a+3)>2*(a-7)*L);
 for(int t=lo+1;t<=L-6;t++){
 int c=L+t;assert(t>=5&&c<(a-1)*(b-1));ll E=ll(a)*b*L/(2*L+t);int jl=1,jh=a;assert(L<=E&&E<a*(L-a+1));
 while(jl+1<jh){int j=(jl+jh)/2;if(j*(L-j+1)<=E)jl=j;else jh=j;}total++;
 if(E<=jl*L){canonical++;continue;}
 int r=(ll(a)*b*c+L+c-1)/(L+c);assert(r==a*b-E);vector<int>M(a),K(a),d(a),e(a),X(a),S(a),D(a),w(a),z(a),U(a),Y(a);
 auto mod=[a](int i){return (i+a)%a;};for(int i=0;i<a;i++){M[i]=(i+1)*r/a-i*r/a;K[i]=b-M[i];assert(M[i]>0&&K[i]>0);}
 assert(*min_element(M.begin(),M.end())>=*max_element(K.begin(),K.end()));
 for(int i=0;i<a;i++){d[i]=M[i]+M[mod(i+1)]-b;e[i]=c-M[i]-M[mod(i-1)];assert(d[i]>0&&e[i]>0);S[i]=M[i]*d[i];X[i]=K[i]*e[i]-r+M[i]+M[mod(i-1)];}
 ll sig=ll(r)*L-ll(c)*E;assert(sig>=0&&accumulate(S.begin(),S.end(),0)-accumulate(X.begin(),X.end(),0)==sig);
 for(int i=0;i<a;i++){D[i]=max(0,X[mod(i+2)]);w[i]=D[i]-S[i];}assert(accumulate(w.begin(),w.end(),0)<=0);
 // Least feasible two-way cyclic transport, independent of the fixed slack choice.
 for(int pass=0;pass<2;pass++)for(int i=a-1;i>=0;i--)z[i]=max(0,z[mod(i+1)]+w[mod(i+1)]);
 for(int i=0;i<a;i++)assert(z[i]<=S[i]&&S[i]-z[i]+z[mod(i-1)]>=D[i]);
 int u=0,lambdalo=INT_MIN,lambdahi=INT_MAX;for(int i=0;i<a;i++){int g=mod(i+2);u+=S[i]-X[g]-((g+1)*sig/a-g*sig/a);U[i]=u;lambdalo=max(lambdalo,-u);lambdahi=min(lambdahi,S[i]-u);}assert(u==0&&lambdalo<=lambdahi);
 min_shift=min(min_shift,lambdahi-lambdalo);int lambda=lambdalo+(lambdahi-lambdalo)/2;vector<const Packet*> P(a);
 for(int i=0;i<a;i++){Y[i]=U[i]+lambda;P[i]=&packet(M[i],d[i],K[mod(i+2)],K[mod(i+3)],Y[i]);}
 for(int g=0;g<a;g++){int i=mod(g-2),j=mod(g-3);auto &A=P[i]->A;auto &B=P[j]->B;assert((int)A.size()==M[i]&&(int)B.size()==M[j]&&max(M[i],M[j])<=e[g]);
 assert(accumulate(A.begin(),A.end(),0)+accumulate(B.begin(),B.end(),0)-M[i]-M[j]==S[i]-Y[i]+Y[j]&&S[i]-Y[i]+Y[j]>=X[g]);
 for(int v=0;v<e[g];v++){int x=v<e[g]-M[i]?0:A[v-e[g]+M[i]],y=v>=M[j]?0:B[M[j]-1-v];assert(x+y<=K[g]);min_slot=min(min_slot,K[g]-x-y);}}
 cert<<a<<','<<b<<','<<t;for(auto p:P)cert<<','<<p->q<<':'<<p->mask;cert<<'\n';paired++;vertices+=a;tight+=*min_element(K.begin(),K.end())<=*max_element(d.begin(),d.end());
 }}cerr<<"a="<<a<<" total="<<total<<" paired="<<paired<<'\n';}
 assert(total==131423&&canonical==103088&&paired==28335&&tight==998);
 cout<<"total="<<total<<" canonical="<<canonical<<" paired="<<paired<<" tight="<<tight<<" vertices="<<vertices<<" min_shift_width="<<min_shift<<" min_slot_margin="<<min_slot<<'\n';
}
