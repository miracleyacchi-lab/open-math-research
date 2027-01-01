// g++ -std=c++17 -O3 small.cpp -o small && ./small
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <unordered_map>
using namespace std;
using I=int64_t;
using Z=__int128_t;
constexpr int X=100000000, V=28;
constexpr I W=100000000000000LL;
static uint16_t spf[X/2+1];
static I base[2][V];
struct Weight { I ordinary=0,other=0,one=0; };
static unordered_map<int,Weight> extra[2][V];
int sig(int p){
    int h=p-1;
    while(h%2==0)h/=2;
    I a=2,b=1;
    for(;h;h/=2,a=a*a%p)if(h%2)b=b*a%p;
    int j=-1;
    while(b!=1){b=b*b%p;++j;}
    assert(j<V-1);
    return j;
}
int main(){
    for(int i=3;i*i<=X+1;i+=2)if(!spf[i/2])
        for(int j=i*i;j<=X+1;j+=2*i)if(!spf[j/2])spf[j/2]=i;
    for(int p=3;p<=X;p+=2)if(!spf[p/2]){
        int v0=sig(p);
        for(I t=p;t<=X;t*=p){
            int q[20]={p},s[20]={v0},l=1;
            int a=int(t+1);
            while(a%2==0)a/=2;
            while(a>1){
                int r=spf[a/2]?spf[a/2]:a;
                q[l]=r;s[l++]=sig(r);
                while(a%r==0)a/=r;
            }
            I w=1+I(Z(W)*(6*Z(t)*t-3*t+2)/(6*Z(t)*t*t));
            // One incompatible prime at most, hence v is among the
            // first two signatures unless there is only one prime.
            for(int i=0;i<(l==1?V:2);i++){
                int v=l==1?i:s[i],e=0;
                if(v<0 || (l>1 && i==1 && s[0]==s[1]))continue;
                for(int j=0;j<l;j++)if(s[j]!=v){
                    if(e){e=-1;break;}
                    e=q[j];
                }
                if(e<0)continue;
                for(int c=0;c<=1;c++){
                    if(!c && t==3)continue;
                    if(c && ((p==3 && t!=3)||(v==0 && (t+1)%3==0)))continue;
                    if(c && v!=0 && e && e!=3)continue;
                    if(!e)base[c][v]+=w;
                    else{
                        auto &item=extra[c][v][e];
                        if(e==t)item.ordinary+=w;
                        else {item.other+=w; if(p!=e)item.one=max(item.one,w);}
                    }
                }
            }
        }
    }
    for(int c=0;c<=1;c++){
        I top=0;
        for(int v=0;v<V;v++){
            I best=0;int r=0;
            for(auto &x:extra[c][v]){
                I z=max(x.second.ordinary+x.second.one,x.second.other);
                if(z>best){best=z;r=x.first;}
            }
            if(c && v>0)assert(base[c][v]+best<541*W/1000);
            else assert(base[c][v]+best<498*W/1000);
            if(v<4)printf("three=%d v=%d base=%lld extra=%lld q=%d\n",c,v,(long long)base[c][v],(long long)best,r);
            top=max(top,base[c][v]+best);
        }
        printf("three=%d max=%lld\n",c,(long long)top);
        assert(top<541*W/1000);
    }
}

