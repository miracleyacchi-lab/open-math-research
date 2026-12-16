#define main mixed_main
#include "mixed_radix.cpp"
#undef main
#include "fixed_groups.hpp"
template<int P> bool ftest(const Layout& l,int trials,int count) {
 auto& [a,b,c,K,N,F,gg]=l;
 for(int u=2;u*u<=P;u++)if(P%u==0)throw runtime_error("not prime");
 // Character roots are used only over C; per-block determinant tests are independent.
 int d=a+b+c;int full=0;
 for(int h=0;h<min(K,count);h++){
  auto& g=gg[h];int n=g.size(), mx=0;
  for(int s=1;s<=trials;s++){
   state=0x9e3779b97f4a7c15ULL*((uint64_t)s+h*trials);
   const auto seed=state;
   vector<vector<int>> mat(N*d,vector<int>(n));
   vector<int>x(a),y(b),z(c);
   for(int t=0;t<N;t++){
    for(int& u:x)u=1+rand64()%(P-1);for(int& u:y)u=1+rand64()%(P-1);for(int& u:z)u=1+rand64()%(P-1);
    int row=t*d;
    for(int u=0;u<n;u++){
     auto [i,j,k]=g[u];
     mat[row+i][u]=y[j]*z[k]%P; mat[row+a+j][u]=x[i]*z[k]%P; mat[row+a+b+k][u]=x[i]*y[j]%P;
    }
   }
   int v=rank_matrix<P>(mat);mx=max(mx,v);
   if(v==n){ cout<<h<<" "<<v<<"/"<<n<<" "<<seed<<" "<<s<<"\n"<<flush;full++;break;}
   if(s==trials){cout<<h<<" "<<mx<<"/"<<n<<" 0 FAIL\n"<<flush;return false;}
  }
 }
 cout<<"Full "<<full<<"/"<<K<<" GF("<<P<<")\n";return full==K;
}
int main(int argc,char** argv){
 if(argc!=4)return 2;
 auto t=read_layout();int s=stoi(argv[2]), count=stoi(argv[3]);
 switch(stoi(argv[1])){
 case 3:return !ftest<3>(t,s,count);
 case 5:return !ftest<5>(t,s,count);
 case 7:return !ftest<7>(t,s,count);
 case 11:return !ftest<11>(t,s,count);
 case 173:return !ftest<173>(t,s,count);
 case 181:return !ftest<181>(t,s,count);
 case 109:return !ftest<109>(t,s,count);
 case 41:return !ftest<41>(t,s,count);
 case 163:return !ftest<163>(t,s,count);
 case 283:return !ftest<283>(t,s,count);
 case 523:return !ftest<523>(t,s,count);
 case 97:return !ftest<97>(t,s,count);
 default:return 2;
 }
}
