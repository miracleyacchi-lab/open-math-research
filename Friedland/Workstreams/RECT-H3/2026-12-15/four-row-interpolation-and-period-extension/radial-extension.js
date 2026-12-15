// Exact base allocations and modular pinning / residual-minor replay.
// Does not assume a random generic rank test or re-prove the cited base local rank lemmas.
"use strict";
const ok=b=>{if(!b)throw Error("invariant");};
function base(s,k,p){
 const J=k-p,n=Math.ceil(Math.max(s+2,Math.floor(s*(s+1)/J)+1)/2)*2,a=s*k+p,b=k*n+2-a,L=k*n,c=k*(b-n),r=a*(b-n),Y=p*n,W=s*(s-1),A=(2*k-3*p)*n;
 ok(s>=100&&2*s<k&&k<=4*s&&3*k<5*p&&3*p<2*k);
 ok(Math.min(a,b)>=2*s+1&&c>Math.max(a,b)&&c<(a-1)*(b-1)&&r*(L+c)===a*b*c&&W<Y&&Y<3*W&&A<W&&J*n>s*(s+1));
 const eta=p%2,m0=Array.from({length:Math.floor(p/2)},()=>[2,3]);if(eta)m0.push([1,2]);
 let x=k-m0.reduce((p,e)=>p+e[1],0);
 for(let e of m0)if(e[0]===2&&x){e[1]++;x--;}ok(x===0);
 const cl=[],dem=[],Ns=[];let start=0;
 for(let j=0;j<m0.length;j++){
   const [m,u]=m0[j],list=Array.from({length:u},(_,i)=>start+i);
   const d=Array(u).fill(W);
   if(m===1)d[1]=W+(2*p-k)*n;
   else if(u===3){d[1]=2*W-A;d[2]=0;}
   else d[3]=W+Y-A;
   ok(d.every(x=>x%2===0&&(x===0||x>=W))&&d.reduce((p,x)=>p+x,0)===u*(Y+W)-m*L);
   for(let x of d){cl.push(j);dem.push(x);}
   for(let i=0;i<m;i++)Ns.push(list);
   start+=u;
 }
 ok(start===k&&Ns.length===p&&dem.reduce((x,y)=>x+y,0)===k*W);
 let tile=0,room=W;const touch=Array.from({length:k},()=>[]);
 for(let i=0;i<k;i++)for(let w=dem[i];w;){
   const f=Math.min(w,room);room-=f;w-=f;touch[tile].push(i);
   if(!room){room=W;tile++;}
 }
 ok(tile===k&&touch.every(z=>z.length<=2));
 const bad=(i,j)=>touch[i].some(u=>cl[u]===cl[j]);
 const actual=Array.from({length:k},(_,i)=>i);
 for(let i=0;i<k;i++)if(bad(i,actual[i])){
   let j=(i+1)%k;while(j!==i&&(bad(i,actual[j])||bad(j,actual[i])))j=(j+1)%k;
   ok(j!==i);[actual[j],actual[i]]=[actual[i],actual[j]];
 }
 ok(actual.every((z,i)=>!bad(i,z)));
 for(let j=0;j<p;j++){
   const supp=new Set(Ns[j]);
   for(let i=0;i<k;i++)if(Math.max(j*k,i*p)<Math.min((j+1)*k,(i+1)*p))supp.add(i);
   Ns[j]=Array.from(supp);
   ok(Ns[j].length<=7);
 }
 return {Ns,n,a,b,c,r};
}
const prime=1009;
function pin(k,p,Ns){
 const q=k-p,M=[];
 for(let j=0;j<p;j++){
   const row=new Map();
   for(let i=0;i<k;i++){
     const q0=Math.min((j+1)*k,(i+1)*p)-Math.max(j*k,i*p);
     if(q0>0)row.set(i,q0);
   }M.push(row);
 }
 // Regularize the bipartite overlap multigraph by completing dummy exception rows.
 const remaining=Array(k).fill(q);let at=0;
 for(let j=p;j<k;j++){
   const row=new Map();let need=k;
   while(need){
     const take=Math.min(need,remaining[at]);ok(take>0);
     row.set(at,take);need-=take;remaining[at]-=take;
     if(!remaining[at])at++;
   }
   M.push(row);
 }
 ok(at===k);
 const frees=Array.from({length:k},()=>[]);
 let pinCount=0,maxSupport=0;
 for(let beta=0;beta<k;beta++){
   const owner=Array(k).fill(-1),place=Array(k).fill(-1);
   function match(j,seen){
     for(const [i,w] of M[j])if(w>0&&!seen[i]){
       seen[i]=1;
       if(owner[i]===-1||match(owner[i],seen)){owner[i]=j;place[j]=i;return true;}
     }
     return false;
   }
   for(let j=0;j<k;j++)ok(match(j,new Uint8Array(k)));
   for(let j=0;j<k;j++)M[j].set(place[j],M[j].get(place[j])-1);
   for(let j=0;j<p;j++){
     const u=place[j],S=Ns[j];
     ok(S.includes(u));
     // The exceptional evaluation is a polynomial in T, evaluated on moment-curve owner lines.
     for(let i of S){
       let w=1;
       for(let t of S)if(t!==u)w=(w*(i-t))%prime;
       ok((w!==0)===(i===u));
     }
     pinCount++;maxSupport=Math.max(maxSupport,S.length);
   }
   for(let i=0;i<k;i++)if(owner[i]>=p)frees[i].push(beta);
 }
 let goodMinors=0;
 for(let i=0;i<k;i++){
   ok(frees[i].length===q);
   let V=1;
   for(let j=0;j<q;j++)for(let l=j+1;l<q;l++)V=V*(frees[i][l]-frees[i][j])%prime;
   ok(V!==0);goodMinors++;
 }
 return {pinCount,goodMinors,maxSupport};
}
let baseCases=0,oddP=0,periodChecks=0,tiles=0;
for(let s=100;s<=140;s+=4)for(let u=0;u<11;u++){
 const k=2*s+1+((73*s+97*u)%(2*s)),lo=Math.floor(3*k/5)+1,hi=Math.ceil(2*k/3)-1;
 if(lo>hi)continue;
 const p=lo+((19*s+u)%(hi-lo+1)),z=base(s,k,p);
 baseCases++;oddP+=p%2;tiles+=k;
 for(let d of [0,1,7,10000000]){
   const S=BigInt(s),K=BigInt(k),P=BigInt(p),A=BigInt(z.a),n=BigInt(z.n+d),B=K*n+2n-A,L=K*n,C=K*(B-n),R=A*(B-n);
   ok(A*B*C===R*(L+C)&&R-BigInt(z.r)===BigInt(d)*(K*(A-S)-P));
   periodChecks++;
 }
}
const original=base(100,211,130);
const models=[];
for(const [s,k,p] of [[100,211,130],[100,233,149],[101,227,143]]){
 const z=base(s,k,p);
 models.push({s,k,p,n0:z.n,b0:z.b,...pin(k,p,z.Ns)});
}
ok(original.n===126&&original.a===21230);
console.log(JSON.stringify({baseCases,oddP,periodChecks,tiles,models}));
