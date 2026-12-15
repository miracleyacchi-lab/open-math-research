// Exact sufficient-gate comparison. Compile g++ -O3 -std=c++17 scan.cpp -o scan.
// Mode 0 prints one-core and two-core unmixed counts, mode 1 compares two-core with mixed.
// Executed as two source variants in the local package; combined archive not rerun.
#include <bits/stdc++.h>
using namespace std;
int cd(int x,int y){return (x+y-1)/y;}
bool mixed=false;
int M(int s,int e,int B,int n,int c){
 if(!e)return 0;
 int nh=s*B-e,u=cd(e,s),Q=max(0,c-nh),v=n-nh;
 int ans=cd(e*max(0,Q-v/u),min(e,B));
 if(!mixed||e<=B||!Q||!v)return ans;
 int H=min(Q,v/u);if(u==1)return ans;
 int h0=(v>=Q?(v-Q)/(u-1):0);
 for(int h:{0,H,min(H,h0),min(H,h0+1)}){
  int k=min(Q-h,v-u*h);ans=min(ans,k+cd(e*(Q-h-k),B));
 }
 return ans;
}
int cap(int s,int B){return s?min(s*B,B+max(0,s-2)):0;}
pair<bool,bool> gates(int a,int b,int c,int r,int E){
 vector<bitset<2048>> dp1(b+1),dp2(b+1);dp1[0][0]=dp2[0][0]=1;
 for(int B=1;B<=b;B++){
  vector<bool> ok1(E+1),ok2(E+1);
  for(int f=0;f<a;f++)for(int s=1;s<=a-f;s++){
   int t=a-f-s;if(t>s)continue;
   for(int e1=0;e1<=cap(s,B);e1++)for(int e2=0;e2<=cap(t,B);e2++){
    int e=f*B+e1+e2;if(e>E)continue;
    int n=a*B-e;if(n<0||n>r)continue;
    if(ok2[e]&&(t||ok1[e]))continue;
    int q=f*max(0,c-n/B)+M(s,e1,B,n,c)+(t?M(t,e2,B,n,c):0);
    if(q<=r-n){ok2[e]=true;if(!t)ok1[e]=true;}
   }
  }
  if(a*B<=E&&a*c<=r)ok1[a*B]=ok2[a*B]=true;
  for(int e=0;e<=E;e++)if(ok2[e])for(int x=B;x<=b;x++){
   dp2[x]|=dp2[x-B]<<e;if(ok1[e])dp1[x]|=dp1[x-B]<<e;
  }
 }
 return {dp1[b][E],dp2[b][E]};
}
int main(){
 long long total=0,single=0,two=0,three=0,perfect=0,perfect2=0,perfectExtra=0;
 map<int,array<int,5>> ct;
 for(int a=9;a<=16;a++)for(int b=a;b<=28;b++)for(int c=a+b;c<(a-1)*(b-1);c++){
  int L=a+b-2,r=cd(a*b*c,L+c),E=a*b-r,S=r*L-c*E;
  if(E<=3*b)continue;total++;ct[a][0]++;
  mixed=false;auto [g1,g2]=gates(a,b,c,r,E);
  mixed=true;auto [g3,g4]=gates(a,b,c,r,E);
  single+=g1;two+=g2;three+=g4;perfect+=g4&&S==0;perfect2+=g2&&S==0;
  perfectExtra+=g2&&!g1&&S==0;
  ct[a][1]+=g1;ct[a][2]+=g2;ct[a][3]+=g4;ct[a][4]+=g4&&S==0;
 }
 for(auto [a,v]:ct)cout<<"a="<<a<<" total="<<v[0]<<" single="<<v[1]<<" two="<<v[2]<<" mixed="<<v[3]<<" perfect="<<v[4]<<"\n";
 cout<<"TOTAL "<<total<<" single="<<single<<" two="<<two<<" mixed="<<three<<" perfect="<<perfect<<" perfectUnmixed="<<perfect2<<" perfectTwoOnly="<<perfectExtra<<"\n";
}
// Observed exact counts (separate executed variants):
// a total single two mixed perfect
// 9 450 61 90 95 5
// 10 626 60 87 95 2
// 11 796 86 111 120 5
// 12 962 94 125 146 4
// 13 1117 99 131 153 6
// 14 1262 100 128 148 7
// 15 1392 101 128 178 11
// 16 1503 90 108 148 5
// TOTAL 8108 691 908 1083 45
// Two-core-only perfect triples: (13,13,54),(13,21,72),(16,20,136).
// All 45 mixed perfect triples were also covered by the unmixed two-core gate.
// This compares sufficient conditions only, not novelty relative to every manuscript.
