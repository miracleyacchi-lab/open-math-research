#include<bits/stdc++.h>
using namespace std;
struct Key{int a,b,c,r,x,y,z;
 bool operator==(const Key& t)const{return !memcmp(this,&t,sizeof(Key));}
 int slack()const{return (a+b+c-2)*r+x*a+y*b+z*c-a*b*c;}
 int vol()const{return a*b*c;}
 bool maybe(int s)const{return s>=0&&max({a*(r+x-b*c),b*(r+y-a*c),c*(r+z-a*b)})<=s&&(a!=1||x>=max(0,b-r-z)*max(0,c-r-y));}
};
struct Hash{size_t operator()(const Key& k)const{size_t h=0;for(int z:{k.a,k.b,k.c,k.r,k.x,k.y,k.z})h=h*1031+z;return h;}};
Key canon(int a,int b,int c,int r,int x,int y,int z){
 if(a>b||(a==b&&x>y)){swap(a,b);swap(x,y);}
 if(b>c||(b==c&&y>z)){swap(b,c);swap(y,z);}
 if(a>b||(a==b&&x>y)){swap(a,b);swap(x,y);}
 return {a,b,c,r,x,y,z};
}
struct Sol{int axis,w,u,v,t;};
unordered_map<Key,Sol,Hash> memo;
long long ticks;long long calls;
bool ok(Key k){
 ++calls;
 int s=k.slack();if(!k.maybe(s))return false;
 if(k.c==1)return k==Key{1,1,1,0,0,0,1}||k==Key{1,1,1,0,0,1,1}||k==Key{1,1,1,1,0,0,0};
 if(k==Key{2,2,3,0,3,3,0})return true;
 if(auto it=memo.find(k);it!=memo.end())return it->second.axis>=0;
 if(--ticks<0)return false;
 int A[]={k.a,k.b,k.c},X[]={k.x,k.y,k.z};int R=k.r;
 struct T{double score;Key l,h;Sol sol;}; vector<T> options;
 for(int axis=2;axis>=0;axis--){
  int i=axis==0?1:0,j=axis==2?1:2;int a=A[i],b=A[j],c=A[axis],x=X[i],y=X[j],z=X[axis],m=a+b-2;if(c<2)continue;
  for(int w=c/2;w>=max(1,c/2-25);w--){
   int q=w*(a*b-R-z);int lo=m?max(0,(q-a*x-b*y+m-1)/m):0,hi=m?min(R,(q+s)/m):R;
   for(int u=max(lo,(R*w)/c-3);u<=min(hi,(R*w+c-1)/c+3);u++){
    int z0=q-m*u; int ll=max(0,(z0-b*y+a-1)/a),hh=min(x,(z0+s)/a);
    for(int v=max(ll,(x*w)/c-4);v<=min(hh,(x*w+c-1)/c+4);v++){
     int l=max(0,(z0-a*v+b-1)/b),h=min(y,(z0+s-a*v)/b);
     for(int t=max(l,(y*w)/c-4);t<=min(h,(y*w+c-1)/c+4);t++){
      Key left=canon(a,b,w,u,v,t,z+R-u),right=canon(a,b,c-w,R-u,x-v,y-t,z+u);
      if(!left.maybe(left.slack())||!right.maybe(right.slack()))continue;
      double pen = (abs(c-2*w)*1.0+abs(u*c-w*R)/(1.+R)+abs(v*c-w*x)/(1.+x)+abs(t*c-w*y)/(1.+y))/c;
      double d=abs(left.slack()-right.slack())/(1.0+s);
      options.push_back({pen+0.13*d+1.0/c-0.10*(left==right)-0.7*(memo.count(left)&&memo.at(left).axis>=0)-0.7*(memo.count(right)&&memo.at(right).axis>=0),left,right,{axis,w,u,v,t}});
     }
    }
   }
  }
 }
 int lim=min<int>(options.size(),k.a==1?40:35);
 partial_sort(options.begin(),options.begin()+lim,options.end(),[](T& l,T&h){return l.score<h.score;});
 for(int j=0;j<lim;j++){
   auto &op=options[j];
   if(ok(op.l)&&ok(op.h)){memo[k]=op.sol;return true;}
   if(ticks<0)return false;
 }
 memo[k]={-1};return false;
}

unordered_map<Key,int,Hash> idx;
vector<vector<int>> out;
ostream& operator<<(ostream&o, const Key&k){return o<<k.a<<" "<<k.b<<" "<<k.c<<" "<<k.r<<" "<<k.x<<" "<<k.y<<" "<<k.z;}
int nc=0;
int insert(Key k,vector<int> row){
 auto it=idx.find(k);if(it!=idx.end())return it->second;
 int i=nc++;idx[k]=i;out.push_back(move(row));return i;
}
int flip(Key k,int src,int op,Key&to){
 to=k;if(op==4)swap(to.a,to.b),swap(to.x,to.y);else swap(to.b,to.c),swap(to.y,to.z);
 return insert(to,{op,k.a,k.b,k.c,k.r,k.x,k.y,k.z,src});
}
int build(Key k){
 if(auto it=idx.find(k);it!=idx.end())return it->second;
 auto [A,B,C,R,X,Y,Z]=k;
 if(A>B||(A==B&&X>Y)){Key h{B,A,C,R,Y,X,Z},n;int q=build(h);return flip(h,q,4,n);}
 if(B>C||(B==C&&Y>Z)){Key h{A,C,B,R,X,Z,Y},n;int q=build(h);return flip(h,q,5,n);}
 if(k.c==1)return insert(k,{R?0:Y?2:1});
 if(k==Key{2,2,3,0,3,3,0})return insert(k,{3});
 Sol sol=memo.at(k);
 auto [axis,w,u,v,t]=sol;
 assert(axis>=0);
 int arr[]={A,B,C},ex[]={X,Y,Z};int i=axis==0?1:0,j=axis==2?1:2;
 int a=arr[i],b=arr[j],c=arr[axis],x=ex[i],y=ex[j],z=ex[axis];
 int l=build({a,b,w,u,v,t,z+R-u}),h=build({a,b,c-w,R-u,x-v,y-t,z+u});
 Key cur={a,b,c,R,x,y,z};int q=insert(cur,{6,a,b,w,c-w,u,R-u,v,x-v,t,y-t,z,l,h});
 if(axis<2)q=flip(cur,q,5,cur);
 if(axis==0)q=flip(cur,q,4,cur);
 assert(cur==k);return q;
}

void load(string filename){
 ifstream fin(filename);
 string line;
 while(getline(fin,line)){
  if(line.size()<2 || line[0]!='6')continue;
  istringstream ss(line);
  int op,a,b,w,d,r,s,x,p,y,q,z,i,j;
  ss>>op>>a>>b>>w>>d>>r>>s>>x>>p>>y>>q>>z>>i>>j;
  int A[]={a,b,w+d},X[]={x+p,y+q,z};
  array<int,3> h{0,1,2};
  stable_sort(h.begin(),h.end(),[&](int u,int v){return make_pair(A[u],X[u])<make_pair(A[v],X[v]);});
  int axis=find(h.begin(),h.end(),2)-h.begin();
  int u=axis==0?1:0;
  if(h[u]==1)swap(x,y);
  Key k=canon(A[0],A[1],A[2],r+s,X[0],X[1],X[2]);
  memo[k]={axis,w,r,x,y};
 }
}
int main(int argc,char**argv){
 for(int i=5;i<argc;i++)load(argv[i]);
 cerr<<"seeded "<<memo.size()<<"\n";

 int a,b,c,r,E,W,S;int count=0,done=0,vol=0,t=atoi(argv[1]);
 int maxnodes=argc>3?atoi(argv[3]):20000;int cap=argc>4?atoi(argv[4]):900000;
 string prefix=argc>2?argv[2]:"";int part=0;
 auto flush=[&](){
  if(out.empty())return;
  ofstream f(prefix+to_string(part)+".dag");part++;
  for(auto &row:out){for(int i=0;i<(int)row.size();++i){if(i)f<<" ";f<<row[i];}f<<"\n";}
  out.clear();idx.clear();nc=0;
 };
 while(cin>>a>>b>>c>>r>>E>>W>>S){
  Key k={a,b,c,r,0,0,0};ticks=t;bool O=ok(k);count++;if(O)done++,vol+=W;
  if(O&&!prefix.empty()){int q=build(k);out.push_back({7,a,b,c,q});}
  cout<<a<<" "<<b<<" "<<c<<" "<<r<<" "<<E<<" "<<W<<" "<<S<<" "<<O<<" "<<(t-ticks)<<" "<<part<<" "<<nc<<"\n";
  if(nc>=maxnodes)flush();
  if(count%100==0)cerr<<count<<" "<<done<<" "<<vol<<" "<<memo.size()<<" "<<calls<<" "<<(double)clock()/CLOCKS_PER_SEC<<"\n";
  if((int)memo.size()>cap){
    for(auto i=memo.begin();i!=memo.end();){
      if(i->second.axis==-1)i=memo.erase(i);else ++i;
    }
    if((int)memo.size()>cap*0.9){
      memo.clear();for(int i=5;i<argc;i++)load(argv[i]);
    }
 }
 }
 flush();cerr<<count<<" "<<done<<" "<<vol<<" "<<memo.size()<<" "<<calls<<" "<<(double)clock()/CLOCKS_PER_SEC<<"\n";
}
