// Exploratory over-approximation, never imported by Lean. Each triple (a,b,d)
// determines at most one c at the top of a fixed rank interval. All quantities
// used in the loop fit in int64_t. No tensor rank test or full P evaluator here.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
using N = std::int64_t;
N ceilDiv(N x, N y){return y == 0 ? 0 : (x+y-1)/y;}
bool corr(N a, N b, N E, N r, N d, N L) {
    if (d>L || r<2*E) return false;
    N k=std::max(ceilDiv(E*E,d*L),ceilDiv(E*r,d*(r-E)));
    N t=ceilDiv(k,a-2), D=d+a-2;
    return t*D<=b-k && D+t*d<=b-k;
}
bool affordable(N a, N b, N E, N d, N L) {
    if(15*d>=L) return false;
    for(N j=19;j*13<=b && j*8<=a && j*j+2<=E+j;j++)
        if((b-j)*E*E<=(j+1)*(b-2*j)*d*L) return true;
    return false;
}
int main() {
    N prev[4]={}, six[4]={}, detail[6]={}, out[4]={}, upper[4]={}, md[4]={}, before[4]={};
    for(N b=5;b<=3499;b++){
        for(N a=(b>=501?2*b/3+1:5);a<=b;a++){
            bool s=(a==5 && b<=97)||(a==6 && b<=70)||(a==7 && b<=95)
                ||(a==8 && b<=89)||(a>=9 && b<=69);
            bool v=a==7 && 96<=b && b<=204;
            bool z=a>=12 && b>=70 && 5*b<=16*a;
            if(!s&&!v&&!z)continue;
            int group=s?0:v?1:b<=500?2:3;
            N L=a+b-2, M=(a-1)*(b-1);
            N J=4;
            while(J+1+8<=a && 3*(J+1)*(J+1)+5*(J+1)<=2*b)J++;
            for(N d=(b>=501?30:2);d<=(z?86:3*b-L);d++){
                N E=L+d, r=a*b-E;
                if(E>3*b || E>=d*d || r<=0 || E%a==0 || E%b==0)continue;
                if(z && (d>b-2 || 3*d>=L || (b>=501 && (15*d>=L || d>E/d+6))))continue;
                if(J>=5&&(J-2)*d>=L)continue;
                if(corr(a,b,E,r,d,L))continue;
                if(z) assert(b-a<=2*d+E/d && b-a<3*d && b-a<=257);
                N c=std::min(M-1,r*L/E);
                if(c<L+5 || c<=b || ceilDiv(a*b*c,L+c)!=r)continue;
                bool central=a<=8 && b>=41 && c+6<=2*L && (d>=b||(a==5&&4*b+8<5*d));
                if(central)continue;
                if(v && !(2*L<c+6 && 2*b+9<=E && (E<=2*b+15 || (7*b<3*E && 3*E<=7*b+15))))continue;
                before[group]++;
                if(z && affordable(a,b,E,d,L)) continue;
                out[group]++;
                if(b>=501) {
                    N diff=d*d-E;
                    N slot=diff==1?0:diff==2?1:diff==d+2?2:diff==d+1?3:diff==d?4:diff==d-1?5:-1;
                    if(slot<0)continue;
                    prev[group]++;
                    if(slot!=0 && slot!=2 && slot!=3)continue;
                    if(slot==2 && E<2*b && d%2==0)continue;
                    assert(d<=84 && 30<=d && b-a<=251 && d<=E/d+2 && E/d<d);
                    detail[slot]++;
                }
                if(b<501)prev[group]++;
                six[group]++;
                upper[group]=std::max(upper[group],b);
                md[group]=std::max(md[group],d);
            }
        }
    }
    const char* label[]={"short","sevenEdge","diagonal_70_500","diagonal_501_3499"};
    puts("group,before_affordable,after_affordable,after_six,after_three,max_b,max_d");
    for(int i=0;i<4;i++)printf("%s,%ld,%ld,%ld,%ld,%ld,%ld\n",label[i],before[i],out[i],prev[i],six[i],upper[i],md[i]);
    N cnt=0;
    for (int i=0;i<6;i++) {cnt+=detail[i];std::fprintf(stderr,"%d,%ld\n",i+1,detail[i]);}
    assert(cnt==six[3]);
}
