function sieve(a,b,c,opts={}) {
 const L=a+b-2,t=c-L,R=Math.ceil(a*b*c/(L+c)),E=a*b-R,sig=R*L-c*E;
 if(E<=2*b) return "upper";
 if(R%a===0) return "div";
 if(R===Math.ceil(a*(2*b+t)/4)&&b>=3*t+8) return "four";
 let m=Math.floor(R/a),h=R-a*m,D=2*m-b
 let all=(f)=>{let out=[];for(let i=0;i<a;i++)out.push(f(i));return out;}
 let M=i=>m+Math.floor((i+1)*h/a)-Math.floor(i*h/a),K=i=>b-M(i),d=i=>M(i)+M(i+1)-b,ell=g=>c-M(g)-M(g-1),N=g=>R-M(g)-M(g-1)
 let kplus=b-m;
 if(D<=0||all(i=>d(i)<=1||K(i+2)<=d(i)||K(i+3)<=d(i)).some(Boolean)) return "zero";
 let rot=opts.rot||0,del=i=>opts.adj?opts.adj[(i+a)%a]:Math.floor((i+1+rot)*sig/a)-Math.floor((i+rot)*sig/a)
 let X=g=>K(g)*ell(g)-N(g)+del(g), C=[0]; for(let i=1;i<a;i++)C.push(C[i-1]+M(i)*d(i)-X(i+2));
 let mid=Math.floor(((D+Math.floor(2*h/a)+.5)*m-Math.max(...C)-Math.min(...C))/2);
 function reg(k,l,p,n,q,m){
   if(k<=0||l<=0)return 0;
   if(k<=Math.min(n,m))return k*Math.min(l,p+q);
   if(p>=l&&q>=l&&p>=Math.ceil(p*n/l)+3&&q>=Math.ceil(q*m/l)+3)return Math.min(k*l,p*n+q*m);
   function single(k,l,p,n){
      if(k<=0||l<=0)return 0;
      if(p<=l||k<=n)return Math.min(k,n)*Math.min(p,l);
      return Math.min(p*n,Math.max(n,Math.min(k,p-3))*l)
   }
   let cuts=(k,l,p,n)=>p<=l?[0,n]:[0,n,Math.max(n,p-3),Math.floor(p*n/l),Math.ceil(p*n/l)];
   let val=0;
   let calc=(u)=>{u=Math.max(0,Math.min(u,k));val=Math.max(val,single(u,l,p,n)+single(k-u,l,q,m))};
   for(let i of cuts(k,l,p,n))calc(i);
   for(let i of cuts(k,l,q,m))calc(k-i);
   if(k<=n)val=Math.max(val,k*Math.min(p,l)+single(k,l-p,q,m));
   if(k<=m)val=Math.max(val,k*Math.min(q,l)+single(k,l-q,p,n));
   return val;
}
 function* shifts(opt){let arr=[], up=opt=="mix"?Math.min(Math.min(...all(i=>M(i)*d(i)-C[i]-1))-mid,opts.steps||30):Math.min(...all(i=>M(i)*d(i)-C[i]-1))+Math.min(...C);let lo=opt=="mix"?Math.max(1-Math.min(...C)-mid,-up):0; if(opt=="mix"){for(let t=0;t<=up;t++) for(let sign of (t==0?[0]:[1,-1])) if(sign*t>=lo)yield mid+sign*t}else{let cm=Math.min(...C);for(let j=0;j<=Math.min(up,opts.steps||30);j++)yield -cm+j} return arr}
 let ys=all(i=>0),Q=all(i=>0),rs=all(i=>0),ps=all(i=>0),fi=i=>(i+a)%a,p=i=>ps[fi(i)],e=i=>+(r(i)>0),q=i=>Q[fi(i)],r=i=>rs[fi(i)]
 let prep=(k)=>{for(let i=0;i<a;i++){ys[i]=C[i]+k;Q[i]=Math.floor(ys[i]/d(i));rs[i]=ys[i]%d(i);ps[i]=M(i)-Q[i]-+(rs[i]>0);if(ys[i]<0||ps[i]<=0)return false}return true};
 function mix(){
 if(!opts.noMix && 3*(D+2)<=m+10 && 100*t<=52*b){
  let base=all(i=> {let ar=all(j=>j==i?0:M(i)+M(j)-b).sort((x,y)=>y-x);return ar[0]+ar[1]+ar[2]<=M(i)&&2*d(i)<=M(i)}).every(Boolean)
  if(base) for(let k of shifts("mix")){if(!prep(k)) continue;
   let ok=true;
   for(let g=0;g<a;g++){
    let i=g-2,j=g-3,P=p(i),Q=q(j),K0=K(g),l=ell(g),ni=d(i)+1,nj=d(j)+1,T=P*ni+Q*nj,rs1=e(i)*(d(i)-r(i)+1),rs2=e(j)*(r(j)+1),h0=T+rs1+rs2;
    if(P<ni||Q<nj||P>K0||Q>K0||p(j)>K0||q(i)>K0||h0>K0*l||reg(K0,l,P,ni,Q,nj)<T){ok=false;break}
    for(let count of [1,2]){
      let rank=reg(K0,l-count,P,ni,Q,nj),req=count==1?Math.max(rs1,rs2):rs1+rs2;
      if(rank+K0*count-T<req){ok=false;break}
    }
    if(!ok)break;
    let blocks=[[q(i),d(i)],[p(j),d(j)]];
    for(let u=g+1;u<g+a-3;u++)blocks.push([p(u),d(u)],[q(u),d(u)]);
    let av=Math.min(...blocks.map(b=>b[0]-b[1]));
    if(reg(K0-av,l,P,ni,Q,nj)<(K0-av)*l){
     for(let mask=1;mask<1<<blocks.length;mask++){
      let cap=0,load=0;
      for(let j=0;j<blocks.length;j++)if(mask>>j&1){let e=blocks[j];load+=e[0];cap+=e[0]-e[1]}
      if(cap>=K0)continue;
      if(cap*l+reg(K0-cap,l,P,ni,Q,nj)<Math.min(K0*l,h0+load)){ok=false;break}
     }
    }
    if(!ok)break;
   }
   if(ok){return "mix"}
  }
 }
 }
 function repeat(){
 if(!opts.noRep && 4*t>=b){
  for(let k of shifts("rep")){if(!prep(k))continue;
   let ok=true; for(let i=0;i<a;i++) {
    let g=i+2,j=i-1,n=d(i)+1, p0=p(i),l=ell(g),K0=K(g),q0=q(j),delta=N(g)-p0-q0-e(i)-e(j)-del(g),l2=l-q0-e(j),pn=p0+e(i);
    if(delta<0||l<=0||(e(i)&&(p0<2*d(i)-r(i)||p0-d(i)+r(i)<K(i+3)))||p0<K0+(pn<=2*l2?3:5)||p0<kplus||(delta<(a-3)*K0&&!(l<=p0&& Math.ceil((K0*l-p0*n)/l)*(a-3)<=delta&&all(u=>p(u)>=2*d(u)+Math.ceil((K0*l-p0*n)/l)).every(Boolean)))||l2<=0){ok=false;break}
    let seam=K0*l2>=pn*n && 2*pn<=5*l2;
    let rep=K0>n && p0-l>=3*q0+1 && 2*pn<=5*l2&&delta>=r(i)+q0*(n-d(j));
    if(!seam&&!rep){ok=false;break}
   }
   if(ok){return "rep"}
  }
 }
 }
 if(100*t>=43*b)return repeat()||mix()||"fail"; return mix()||repeat()||"fail";
}
function run(a,lo=(a===5?35:24),hi=2599){
  const counts={upper:0,div:0,four:0,mix:0,rep:0,fail:0},failures=[];
  for(let b=lo;b<=hi;b++){
    for(let c=a+b-1;c<2*b;c++){
      let t=c-a-b+2,s=sieve(a,b,c,{steps:24});
      if(s==='fail'){
        for(let rot=0;rot<a&&s==='fail';rot++) s=sieve(a,b,c,{steps:100,rot});
      }
      if(s==='zero'||s==='fail'){failures.push([b,t]);s='fail'}
      counts[s]++;
    }
  }
  return {a,lo,hi,counts,failures};
}
function seam6(b,s,opts={}) {
 let a=6,c=2*b+s,L=b+4,R=Math.ceil(a*b*c/(L+c)),E=a*b-R,sig=R*L-c*E,range=[0,1,2,3,4,5];
 if(E<=2*b+1)return 1;
 if(R%6===0)return 2;
 let K=i=>Math.floor((i+1)*E/a)-Math.floor(i*E/a),M=i=>b-K(i),D=i=>M(i)+M(i+1)-b,H=i=>Math.min(D(i),K(i+3)-1),m=i=>M(i)-K(i+3),ell=g=>c-M(g)-M(g-1),kp=Math.ceil(E/6),mins=Math.min(...range.map(m));
 let Y=range.map(i=>M(i)*D(i)-K(i+2)*ell(i+2)+R-M(i+1)-M(i+2));
 if(Y.reduce((x,y)=>x+y,0)!==sig)throw Error("budget");
 if(range.some(i=>K(i)<=0||K(i)>=b||D(i)<1||D(i)>=K(i+2)||D(i)>K(i+3)))return 0;
 function test(adjust){
   let C=[],w=0;for(let i of range)C[i]=(w+=Y[i]-adjust[i]); if(w!==0)throw Error("slack");
   let t0=-Math.min(...C),h0=Math.min(...range.map(H)),f=i=>(i+6)%6;
   for(let shift=1;shift<=h0;shift++) {
    let z=i=>C[f(i)]+t0+shift,p=i=>z(i)%H(i),l=i=>Math.floor(z(i)/H(i)),n=i=>M(i)-l(i)-1;
    if(range.some(i=>p(i)<=0||n(i)<kp||n(i)<K(i+3)+D(i)-p(i)||ell(i+2)<M(i)-l(i)+l(i-1)+1))continue;
    let wide=mins>=kp&&range.every(i=>K(i+2)-p(i-1)-1>=2*l(i));
    let narrow=range.every(i=>{let g=i+2,r=l(i)+l(g+1)+l(g+2)+2;return p(i-1)+1+r<=Math.min(K(g),mins)&&K(g)-p(i-1)-1>=r+l(i)});
    if(wide||narrow){return true}
   }
   return false;
 }
 for(let rot=0;rot<a;rot++){
  let count=sig,adj=range.map(()=>0);for(let k of range){let i=(k+rot)%6;let z=Math.min(count,Math.max(0,Y[i]));count-=z;adj[i]=z}
  if(test(adj))return 3;
 }
 for(let rot=0;rot<a;rot++){let adj=range.map(i=>Math.floor((i+1+rot)*sig/6)-Math.floor((i+rot)*sig/6));if(test(adj))return 4}
 return 0;
}

function seamGate(b,s) {
 let hit=seam6(b,s);
 if(hit)return ["","upper","div","integerPos","integerBal"][hit];
 let a=6,c=2*b+s,L=b+4,R=Math.ceil(a*b*c/(L+c)),sig=R*L-c*(a*b-R);
 let M=i=>Math.floor((i+1)*R/a)-Math.floor(i*R/a),K=i=>b-M(i),d=i=>M(i)+M(i+1)-b,ell=g=>c-M(g)-M(g-1),N=g=>R-M(g)-M(g-1),Y=Array.from({length:6},(_,g)=>M(g-2)*d(g-2)-K(g)*ell(g)+N(g));
 for(let rot=0;rot<6;rot++){
  let w=sig,adj=[0,0,0,0,0,0];for(let i=rot;i<rot+6;i++){adj[i%6]=Math.min(w,Math.max(0,Y[i%6]));w-=adj[i%6]}
  if(w!==0)throw Error("adjustment");
  for(let opt of [{rot},{adj},{adj:Y.map((_,j)=>j===rot?sig:0)}]){
   let v=sieve(6,b,c,{steps:100,...opt});if(v==="rep"||v==="mix")return v;
  }
 }
 return "fail";
}
function runSeam() {
 let counts={upper:0,div:0,integerPos:0,integerBal:0,rep:0,mix:0,fail:0},failures=[];
 for(let b=31;b<=4319;b++)for(let s=0;s<=4;s++){
    const k=seamGate(b,s);counts[k]++;if(k==="fail")failures.push([b,s]);
 }
 return {a:6,lo:31,hi:4319,counts,failures};
}

for (let a of [5,6]) console.log(JSON.stringify(run(a)));
console.log(JSON.stringify(runSeam()));

function runBridge(){
 let counts={upper:0,div:0,four:0,mix:0,rep:0,fail:0},failures=[];
 for(let b=2600;b<2800;b++){
  for(let t=Math.floor(b/2)-139;20*t<9*b;t++){
   let s=sieve(6,b,b+4+t,{steps:24});if(s==='zero'||s==='fail'){failures.push([b,t]);s='fail'}
   counts[s]++;
  }
 }
 return {a:6,lo:2600,hi:2799,counts,failures};
}
console.log(JSON.stringify(runBridge()));
