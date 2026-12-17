function shortGateScan(lo,hi){
let seen=0, transitions={}, un=[], by={};
for(let a=lo;a<=hi;a++) for(let delta=1;delta<=a-3;delta++){
const s=a-2-delta,D=a+s-2,P=a*D*delta;
for(let par=0;par<2;par++){
const b0=a+par;let bestSeed=0,bestWitness=null,j0=0,proved=false;
let jr=((-a*(2*b0+s-a+2)%4)+4)%4;jr=jr||4;
const up=Math.ceil((Math.ceil(P/jr)-D)/2)+2;
for(let b=b0;b<=up;b+=2){
const c=b+s,L=a+b-2,S=2*b+D,x=b+c,N=a*b*c,r=Math.ceil(N/S),E=a*b-r,J=4*r-a*(x-a+2),sigma=r*S-N;
let mode="";
if(b<=3*a)mode="known3a";
let n=1;while(n+1<a&&(n+1)*(L-n)<=E)n++;
if(!mode&&E<=n*L)mode="positive";
if(!mode){
const jp=(n+1)*L-E,W=n*(n-1),eq=Math.floor(L/jp),rem=L%jp,G=jp-rem,u=(n+1)*c-r,v=c-u,mu=Math.ceil((L-jp)/jp);
if(n>=2&&v>=mu*u)mode="cyclic";else if(n>=6&&G<=eq*W)mode="peeled";else if(n>=30&&G<=(eq+1)*W)mode="beyond";else if(n>=60&&E-n*L<20)mode="smallY";
}
if(J!==j0){seen++;j0=J;proved=false;if(!mode&&J<=bestSeed)mode="seed";transitions[mode||"open"]=(transitions[mode||"open"]||0)+1;
 if(!mode){by[a]=(by[a]||0)+1;un.push([a,delta,par,J,b,c,n,E-n*L,bestSeed,bestWitness]);}
}
if(mode)proved=true;
if(proved){
const rmin=(a*(x-a+2)+jr)/4,cost=2*(rmin-a+1);
let low=0,high=a;while(low<high){let k=(low+high+1)>>1;if(k*(x+a-k-1)<=cost)low=k;else high=k-1;} // projectivized stratum -1 gives strict if <= cost
const K=low+1; low=0;high=Math.min(b,c);
while(low<high){let m=(low+high+1)>>1;if(m*(x-m)<=rmin)low=m;else high=m-1;} const ordinary=low;
let pmax=Math.min(Math.floor(ordinary/2),K-1), pmin=Math.max(1,K-Math.floor((a-2)/2)), C=0;
if(pmin<=pmax){let ph=Math.max(pmin,Math.min(pmax,Math.floor((K-1)/2))),g=K-ph;C=Math.max((ph+1)*g,ph<pmax?(ph+2)*(g-1):0);}
let seed=Math.min(J-4*sigma,C,Math.floor(a*delta/2));
while((seed-jr)%4!==0)seed--;
if(seed>bestSeed){bestSeed=seed;bestWitness=[b,seed,C,sigma,mode];}
}
}}}return {lo,hi,seen,transitions,by,un};}

function cert(z,mode=0){
const [a,dl,par,j,b,c,s,Y]=z,L=a+b-2,r=Math.ceil(a*b*c/(L+c)),t=s+1,J=L-Y,W=s*(s-1),T=W-2,u=t*c-r,m=Math.ceil(u*Y/J),p=u+m,G=J-Y;
if(!(Y>0&&L<2*J&&2*J-L<=2*W&&p<=c))return {fail:"budget",p,c,G,W};
let demand=Array.from({length:u},(_,i)=>i<m?2*W-G:W+Y),mate=Array(u).fill(-1),bridges=[],odd=[];
for(let i=0;i<u;i++)if(demand[i]%2)odd.push(i);
if(mode&1)odd.reverse();
for(let i=0;i+1<odd.length;i+=2){let j=odd[i],k=odd[i+1];mate[j]=k;mate[k]=j;demand[j]--;demand[k]--;bridges.push([j,k]);}
if(odd.length%2)demand[odd[odd.length-1]]++;
let Z=Math.max(0,(demand.reduce((x,y)=>x+y,0)-p*T)/2),units=[];
let ord=Array.from({length:u},(_,i)=>i);if(mode&2)ord.reverse();
for(let i of ord){const x=Math.min(Z,Math.ceil(demand[i]/W),demand[i]/2);Z-=x;demand[i]-=2*x;for(let k=0;k<x;k++)units.push(i);}
if(Z||units.length+bridges.length>p)return {fail:"Z",Z};
const packets=Array.from({length:p},()=>({pieces:[],unit:null}));let used=0,prev=Array(u).fill(0);
while(true){
 let a0=ord.find(i=>demand[i]>0&&demand[i]<T); if(a0===undefined)break;
 let large=ord.filter(i=>demand[i]>=T).sort((i,j)=>(i<m)-(j<m)||prev[i]-prev[j]||((mode&4)?j-i:i-j));
 if(!large.length){for(let i of ord)if(demand[i]>0){if(used>=p)return {fail:"tiny"};packets[used++].pieces.push([i,demand[i]]);demand[i]=0;}break;}
 if(used>=p)return {fail:"pack"};
 let j=large[0],h=demand[a0];packets[used++].pieces.push([a0,h],[j,T-h]);demand[a0]=0;demand[j]-=T-h;prev[j]++;
}
let cur=used,remaining=T;
for(let i of ord)while(demand[i]>0){if(cur>=p)return {fail:"tile"};
 let h=Math.min(remaining,demand[i]);packets[cur].pieces.push([i,h]);demand[i]-=h;remaining-=h;if(!remaining){cur++;remaining=T;}
}
if(packets.some(k=>k.pieces.length>2))return {fail:"three"};
for(const pair of (mode&8?bridges.slice().reverse():bridges)){let k=packets.findIndex(v=>!v.unit&&!v.pieces.some(z=>pair.includes(z[0])));if(k<0)return {fail:"bridge"};packets[k].unit=pair;}
for(const i of units){const k=packets.findIndex(v=>!v.unit);if(k<0)return {fail:"unit"};packets[k].unit=[i];}
const forbidden=packets.map((z)=>{let f=new Set();let add=i=>{f.add(i);if(mate[i]>=0)f.add(mate[i]);};z.pieces.forEach(x=>add(x[0]));if(z.unit){z.unit.forEach(i=>{add(i);if(z.unit.length===2&&i<m)f.add(u+i);});}return f;});
let srcAt=Array(c).fill(-1),source=Array(p).fill(-1);
const match=(k,seen)=>{for(let x=0;x<c;x++){let j=(x+((mode>>4)&7))%c;if(seen[j]||forbidden[k].has(j))continue;seen[j]=true;
 if(srcAt[j]<0||match(srcAt[j],seen)){srcAt[j]=k;source[k]=j;return true;}}
return false;};
for(let k=0;k<p;k++)if(!match(k,new Uint8Array(c)))return {fail:"match",k};
let donor=Array.from({length:u},()=>new Set()),bridge=Array(u).fill(-1);
for(let k=0;k<p;k++){const d=source[k],v=packets[k];v.pieces.forEach(x=>donor[x[0]].add(d));if(v.unit){if(v.unit.length===1)donor[v.unit[0]].add(d);else v.unit.forEach(i=>bridge[i]=d);}}
let maxFixed=0,maxordinary=0,minSlack=10000;for(let i=0;i<u;i++){const S=donor[i];maxordinary=Math.max(maxordinary,S.size);if(i<m)S.add(u+i);const fixed=s+[...S].reduce((x,d)=>x+(d<u?s:t),0)+(bridge[i]>=0?3:0);maxFixed=Math.max(maxFixed,fixed);minSlack=Math.min(minSlack,b-fixed);if(fixed>b)return {fail:"count",i,fixed,b,maxordinary,mode};}
return {a,b,c,s,Y,r,L,J,W,u,m,p,mode,maxFixed,maxordinary,minSlack,
  packed:packets.map((z,k)=>[source[k],z.pieces,z.unit]),mate};
}
function verifyOne(z,cert){
const [a,dd,pa,jPlateau,b,c,s,Y]=z,L=a+b-2,r=Math.ceil(a*b*c/(L+c)),t=s+1,J=L-Y,W=s*(s-1),T=W-2,u=t*c-r,m=Math.ceil(u*Y/J),p=u+m,G=J-Y,Delta=t*(L-t+1)-(a*b-r);
function check(x,msg){if(!x)throw Error(JSON.stringify({fail:msg,z}));}
check(r===(t-s)*(c-u)+s*c&&Delta>0&&Y>0&&Y<J&&G<=2*W&&p<=c&&s>=6&&a-s>=t,"gates");
check(cert.packed.length===p,"template count");
const ordinary=Array(u).fill(0), partners=Array(u).fill(-1),sources=new Set(),donors=Array.from({length:u},()=>new Set()),bridge=Array(u).fill(-1);
for(const [d,P,unit] of cert.packed){check(d>=0&&d<c&&!sources.has(d),"actual source");sources.add(d);
check(P.length<=2&&P.reduce((r,x)=>r+x[1],0)<=T&&P.every(([i,h])=>i>=0&&i<u&&h>0&&h%2===0),"packet pieces");
for(const [i,h] of P){ordinary[i]+=h;donors[i].add(d);}
if(unit){check(Array.isArray(unit)&&(unit.length===1||unit.length===2)&&unit.every(i=>i>=0&&i<u),"unit");
 if(unit.length===1){ordinary[unit[0]]+=2;donors[unit[0]].add(d);}
 else{const [i,k]=unit;check(i!==k&&partners[i]<0&&partners[k]<0,"matched endpoints");partners[i]=k;partners[k]=i;bridge[i]=bridge[k]=d;}
}}
let maxFixed=0,minWidth=Infinity,minExterior=Infinity;for(let i=0;i<u;i++){
const desired=i<m?2*W-G:W+Y,k=partners[i],D=donors[i];
check(k<0? (ordinary[i]===desired||ordinary[i]===desired+1):ordinary[i]===desired-1,"exact demand");
check(!D.has(i)&&(k<0||!D.has(k)),"self/partner ordinary");
if(k>=0){const d=bridge[i];check(d!==i&&d!==k&&!D.has(d)&&!donors[k].has(d)&&d!==(i<m?u+i:-1)&&d!==(k<m?u+k:-1),"clean bridge");}
const union=new Set(D);if(i<m)union.add(u+i);
const fixed=s+[...union].reduce((x,d)=>x+(d<u?s:t),0)+(k>=0?3:0),N=r-fixed;
check(fixed<=b&&N>L,"fixed/exterior");maxFixed=Math.max(maxFixed,fixed);minWidth=Math.min(minWidth,b-fixed);minExterior=Math.min(minExterior,N-L);
}
return {a,b,c,r,s,Y,maxFixed,minWidth,minExterior};
}

function checkRange(lo,hi,seen,un,good){
 const audit=shortGateScan(lo,hi),accepted=[],bad=[];
 for(const z of audit.un){
   let w=null;
   for(let mode=0;mode<64;mode++){const v=cert(z,mode);if(!v.fail){w=verifyOne(z,v);break;}}
   if(w)accepted.push(w);else bad.push(z);
 }
 if(audit.seen!==seen||audit.un.length!==un||accepted.length!==good)throw Error("count");
 return {lo,hi,seen:audit.seen,transitions:audit.transitions,accepted:accepted.length,bad,minWidth:Math.min(...accepted.map(x=>x.minWidth)),minExterior:Math.min(...accepted.map(x=>x.minExterior)),maxFixed:Math.max(...accepted.map(x=>x.maxFixed))};
}
const R=[checkRange(14,30,15187,304,291),checkRange(31,62,249085,71,69)];
const expected=["14,52,57","14,55,61","14,70,81","16,181,191","16,78,86","16,85,95","17,163,165","18,105,115","20,145,159","22,171,185","22,186,203","24,221,239","26,283,306","38,640,675","50,1141,1188"];
const got=R.flatMap(q=>q.bad.map(z=>[z[0],z[4],z[5]].join(","))).sort();
if(JSON.stringify(got)!==JSON.stringify(expected))throw Error("exception set");
console.log(JSON.stringify(R,null,2));
console.log("Exact leftover bases mapped to SMALL_Y_BASES and TWO_EXCESS_BASES:",got.length);
