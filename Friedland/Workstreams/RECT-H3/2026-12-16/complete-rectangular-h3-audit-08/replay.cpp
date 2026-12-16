// Independent integer interval replay of BRAID_WINDOW, plus partial parking.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
using namespace std; using I=long long;
I cd(I x,I y){assert(x>=0&&y>0);return x/y+(x%y!=0);}
I rankr(I a,I b,I t){I L=a+b-2;return cd(a*b*(L+t),2*L+t);}
struct Result {int method=0,park=0; I v=0;};
Result gate(I a,I b,I x,I y,bool improved){
 I m=rankr(a,b,x)/a, M=cd(rankr(a,b,y),a), k=b-m,K=b-M;
 I d=2*rankr(a,b,x)/a-b,D=cd(2*rankr(a,b,y),a)-b;
 I cap=min(d+1,K-D-1); if(d<1||m<k||cap<2)return {};
 I copies=(D+1)/(cap*(cap-1)),res=(D+1)%(cap*(cap-1));
 I lo=2,hi=cap; while(lo<hi){I mid=(lo+hi)/2;if(mid*(mid-1)>=res)hi=mid;else lo=mid+1;}
 I last=res?lo:0; assert(!last||(last>=2&&last<=cap&&last*(last-1)>=res&&(last==2||(last-1)*(last-2)<res)));
 I W=copies*cap+last; assert(copies*cap*(cap-1)+last*(last-1)>=D+1);
 I T=W+(W+2*b+a+y)/d,p=m-T-2,nu=M+T-2*W;
 I v=cd(nu,K),oldv=v;
 if(p>=k+3&&(W+1)*(K-D-1)>=M+T-W+D+1)v=0;
 if(improved&&p>=D){I C=max(0LL,(W+1)*min(K-D-1,p-D)-(W+D+1));v=min(v,cd(max(0LL,nu-C),K));}
 if((a-3)*m+W+2<T*(k-d)+k*(2+v))return {};
 I H=a-2+x-D-T-2-v;
 int method=0;
 if(p>=k+3)method=1;
 else if(p>=D+1&&H>=M-W-1)method=2;
 else if(p>=D+4&&(p-3)*H>=p*(D+1))method=3;
 if(!method)return {};
 return {method, v==0?2:(v<oldv?1:0),v};
}
struct Stats{I pairs=0,boxes=0,triples=0;map<pair<int,int>,I> cnt;};
void scan(I a,I b,I lo,I hi,bool improved,Stats& s,I& cursor){
 assert(lo==cursor); auto g=gate(a,b,lo,hi,improved);
 if(!g.method){assert(lo<hi);I mid=(lo+hi)/2;scan(a,b,lo,mid,improved,s,cursor);scan(a,b,mid+1,hi,improved,s,cursor);return;}
 cursor=hi+1;s.boxes++;s.triples+=hi-lo+1;s.cnt[{g.method,g.park}]++;
}
int main(){for(bool improved:{false,true}){Stats s;for(I a=25;a<=47;a++)for(I b=4*a;b<400*a;b++){
 I L=a+b-2,low=0,high=b;while(low<high){I m=(low+high+1)/2;if(m*(m+a+3)<=2*(a-7)*L)low=m;else high=m-1;}
 I cut=low; assert(cut*(cut+a+3)<=2*(a-7)*L&&(cut+1)*(cut+a+4)>2*(a-7)*L);
 I first=1+max(cut,b<150*a?b/3:12*b/25);assert(first>=5&&first<=b&&L+b<(a-1)*(b-1));
 I cursor=first;s.pairs++;scan(a,b,first,b,improved,s,cursor);assert(cursor==b+1);
 }
 cout<<(improved?"partial":"original")<<" pairs="<<s.pairs<<" intervals="<<s.boxes<<" triples="<<s.triples<<"\n";
 for(auto [key,v]:s.cnt)cout<<" method="<<key.first<<" parking="<<key.second<<" count="<<v<<"\n";
 }}
