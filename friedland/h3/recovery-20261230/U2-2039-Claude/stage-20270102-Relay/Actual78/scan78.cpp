#include <algorithm>
#include <cstdio>
#include <vector>
#include <cstdlib>
using namespace std;
using I=long long;
int main(int argc,char** argv){
  int hit[2]={},un=0,twice=0,ax[2][2]={};
  for(I a=25;a<=47;a++)for(I b=4*a;b<400*a;b++){
    I L=a+b-2;
    vector<pair<I,I>> rows;
    for(int i=0;i<2;i++){
      I A=i?b:a, B=i?a:b, s=A/2;
      if(A%2)continue;
      for(I k=3*b/s+1;k<B;k++){
        I g=k-2*B*L%k;
        if(g>2)continue;
        I m=2*B-k,r=s*m+1,c=(m*L+g)/k;
        if(r>827155||c<L+5||3*b>=a*b-r||2*r%a==0||2*r%b==0)continue;
        if(c>= (a-1)*(b-1) || r*L/(a*b-r)!=c)continue;
        if((a*b*c+L+c-1)/(L+c)!=r||m+2>=2*B||(m-B)/(k-2)+3>s)continue;
        rows.emplace_back(r,c);
        hit[i]++; ax[i][g-1]++;
      }
    }
    sort(rows.begin(),rows.end());
    auto e=unique(rows.begin(),rows.end());twice+=rows.end()-e;
    for(auto w=rows.begin();w!=e;w++){
       un++; if(argc>1)printf("%lld,%lld,%lld,%lld\n",a,b,w->second,w->first);
    }
  }
  fprintf(stderr,"axis %d %d union %d double %d g %d %d %d %d\n",hit[0],hit[1],un,twice,ax[0][0],ax[0][1],ax[1][0],ax[1][1]);
}
