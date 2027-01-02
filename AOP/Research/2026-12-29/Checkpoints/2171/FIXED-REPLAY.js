const INF=1e20,M=199;
function qb(s,a,q){let lim=Math.min(a+1,Math.floor((s+6-2*(6-q))/q)),v=INF;for(let u=2;u<=lim;u++)v=Math.min(v,u**(q-1)*Math.max(u,s+6-5*u));if(s>=13){if(q===3)v=Math.max(v,4*(s-4));if(q===4)v=Math.max(v,8*(s-4));if(q===5)v=Math.max(v,16*(s-4))}return v}
const cache={};function vals(g,s,p){let key=g+","+s+","+p;if(key in cache)return cache[key];let a=g-s,z=s-6-p;if(a<2||z<0||z>p*(a-2))return cache[key]=null;let N;if(a===2)N=2**(6-p)*3**p;else{let q=Math.floor(z/(a-2)),r=z%(a-2);N=2**(6-p)*(a+1)**q*3**(p-q-(r?1:0))*(r?r+3:1)}let T=Math.max(4*s-24,p<=4?N/12:N/18,p===1?N/8-4:p===2?N/8-2*(s-2):0);let Ts=[0,N/3,N/4,p===1?N/4-8:p===2?N/6:N/9,p===1?N/8-4:N/12,p===1?5*N/32-1:p===2?N/8:N/12,T];let Qs=[0];for(let q=1;q<=5;q++)Qs[q]=a*qb(s,a,q);Qs[6]=a*N;return cache[key]={N,P:a*N,Ts,Qs,a}}
function touch(g,p){let lo=Math.max(6+p,Math.ceil((g+p+3)/2)),out=null;for(let s=lo;s<g;s++){let v=vals(g,s,p);if(!v)continue;if(!out)out={N:v.N,P:v.P,Ts:v.Ts.slice(),Qs:v.Qs.slice()};else{out.N=Math.min(out.N,v.N);out.P=Math.min(out.P,v.P);for(let q=1;q<=6;q++){out.Ts[q]=Math.min(out.Ts[q],v.Ts[q]);out.Qs[q]=Math.min(out.Qs[q],v.Qs[q])}}}return out}
function build(g,r,v,nextcap,limit){if(!v)return 0;let ans=0;for(let j=0;j<=Math.min(limit,g-r-1);j++){let U=r+j*g;let cap=Math.floor((v.P-2*r-j)/(2*g-1));if(cap<limit)continue;let cap2=0;for(let q=1;q<=6;q++){if(v.Ts[q]<U)continue;let z=Math.floor(v.N-(q+1)*U+j);if(q<6)z=Math.min(z,Math.floor((v.Qs[q]-1-r-j)/(g-1)));cap2=Math.max(cap2,z)}cap=Math.min(cap,cap2);if(cap<limit)continue;let rr=r+j;if(rr===g-1)cap=Math.min(cap,Math.floor(v.P/g)-g-1);else cap=Math.min(cap,nextcap(rr));ans=Math.max(ans,cap)}return Math.max(0,Math.min(10000,ans))}
let highs=[],lows=[],cnt={},strata={};
for(let p=1;p<=6;p++)for(let lim=1;lim<=3;lim++){
 let zt=Array.from({length:M+1},(_,g)=>new Int16Array(g+1));
 for(let g=15;g<=M;g++){let vt=touch(g,p);if(vt)for(let r=1;r<g;r++)zt[g][r]=lim===1&&r===1?1:build(g,r,vt,rr=>zt[g-1][rr],lim)}
 let unresolved=0,shapes=0;
 for(let s=6+p;s<M;s++){
  let zu=Array.from({length:M+1},(_,g)=>new Int16Array(g+1));
  for(let g=15;g<=M;g++){let vu=vals(g,s,p);if(!vu)continue;let a=vu.a,maxOther=s-p-4,minOther=Math.ceil((s-6+p)/p);for(let r=1;r<g;r++)zu[g][r]=lim===1&&r===1?1:build(g,r,vu,rr=>{let u=zu[g-1][rr],t=zt[g-1][rr];if(a-1>maxOther)return u;if(a-1<minOther)return t;return Math.min(u,t)},lim)}
  for(let G=Math.max(61,s+2);G<=M;G++){let A=G-s+1,J=s-1;if(A>=4*J||!vals(G,s,p))continue;shapes++;
   for(let r=1;r<G;r++){let cap=zu[G][r];if(lim<3){if(cap<lim){unresolved++;lows.push([G,A,p,lim,r])}}else for(let h=Math.max(3,cap+1);h<G;h++){
    let k=G-r;if(h>=Math.max(r,k))continue; // accepted all-aspect high-M; H/G<G<=.502N
    if(3*J<=A&&2*r>=G&&h<r)continue; // accepted genuine marker-free high e low m, J>=7
    if(3*J<=A&&h>=r&&h<k){let R=Math.ceil(k/(h-r+1));if(R*r<=A-1&&h+2*(J+1)+2*R+2<=32*(J-3))continue} // accepted exact K6 fullA low Hartogs
    unresolved++;highs.push([G,A,p,h,r])
   }}
  }
 }cnt[p+","+lim]=unresolved;strata[p]=shapes;
}
if(lows.length!==0||highs.length!==90)throw Error("coverage");
for(let [G,A,p,h,r] of highs){
 if(p!==1)throw Error("unexpected p");let b=G-A-3,P=32*A*b,N=P/2,P0=N,j=G-r-1,U=r+j*G,hp=h-j,H=h*G+r,H0=(h+1)*(G-1);
 if(!(j>=0&&j<=h&&H0-(G-1)>=1&&P0>=H+H0&&N>=18*U&&hp+7*U<=N&&P0>=G*(h+1+G)))throw Error("min-axis");
}
console.log({cnt,strata,high90:highs,lowCount:lows.length,minAxisBad:0});
