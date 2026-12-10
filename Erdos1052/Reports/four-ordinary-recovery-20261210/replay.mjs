// Exact integer replay for recovered four-ordinary results.
function fourReplay(){
const M=100000,S=10n**20n,K=190000n,Q=2310n,phi=480n,D=Q*BigInt(M)**2n,N=phi*(Q+BigInt(M)),Tn=2n**21n,Td=2n**20n+1n;
const ceil=(a,b)=>(a+b-1n)/b;
const flags=new Uint8Array(M+1);flags.fill(1,2);for(let p=2;p*p<=M;p++)if(flags[p])for(let j=p*p;j<=M;j+=p)flags[j]=0;const P=[];for(let p=3;p<=M;p+=2)if(flags[p])P.push(p);
function v(n,p){let k=0;while(n%p===0){n/=p;k++;}return k;}
function factor(n){let f=[];for(let p=2;p*p<=n;p+=(p===2?1:2)){let e=0;while(n%p===0){n/=p;e++;}if(e)f.push([p,e]);}if(n>1)f.push([n,1]);return f;}
const F0=new Map([[3,1],[5,1],[7,1],[13,1],[11,2]]),masks=new Map;
function powmod(p,e,q){let x=BigInt(p)%q,y=1n;for(let k=0;k<e;k++)y=y*x%q;return y;}
function mask(q,b){const key=q+":"+b;if(masks.has(key))return masks.get(key);const mod=BigInt(q)**BigInt(b+1),A=new Uint16Array(P.length);for(let j=0;j<P.length;j++){const p=BigInt(P[j])%mod;let x=p*p%mod;for(let e=2;e<9;e++){if((x+1n)%mod===0n)A[j]|=1<<(e-2);x=x*p%mod;}}masks.set(key,A);return A;}
let checks=0;
function bound(F,reserve,lowerP=0){
checks++;const sup=new Map(reserve?[[5,1]]:[]);
for(const [p,e] of F){let c=Number(BigInt(p)**BigInt(e)+1n);if(!Number.isSafeInteger(c))throw Error("unsafe");for(const [q,h] of factor(c))sup.set(q,(sup.get(q)||0)+h);}
const caps=[...F].sort((x,y)=>x[0]-y[0]).map(([p,e])=>[p,e-(sup.get(p)||0)]);if(caps.some(x=>x[1]<0))return 0n;
const mm=caps.map(([q,b])=>mask(q,b)),E=[];
for(let i=0;i<P.length;i++){let p=P[i];if(F.has(p))continue;let e=Math.max(2,sup.get(p)||0,p===lowerP?3:2),m=0;for(const t of mm)m|=t[i];while(e<9&&(m&(1<<(e-2))))e++;E.push({p,e,free:true});}
for(const [q,b] of caps)if(b>0){const g=E.filter(x=>x.free&&(powmod(x.p,x.e,BigInt(q))+1n)%BigInt(q)===0n);for(const x of g){x.free=false;let p=BigInt(x.p),d=p**BigInt(x.e);x.gn=p*(d+1n);x.gd=p*d+1n;}g.sort((x,y)=>{let z=x.gn*y.gd-y.gn*x.gd;return z>0n?-1:z<0n?1:0;});for(let i=b;i<g.length;i++)g[i].e++;}
let u=ceil(S*D,D-N);for(const x of E){let d=BigInt(x.p)**BigInt(x.e);u=ceil(u*(d+1n),d);}for(const [p,e] of F){let d=BigInt(p)**BigInt(e);u=ceil(u*(d+1n),d);}return u;}
const admissible=(b,res)=>res?b*(K+1n)*Td>=S*K*Tn:b*Td>=S*Tn;
const F=new Map(F0),rounds=[];let b;
while(true){b=bound(F,true);if(!admissible(b,true))break;const forced=[];for(const p of P){if(BigInt(p*p)>=K)break;if(F.has(p))continue;const ok=[...F].every(([q,e])=>[...F].reduce((a,[r,f])=>a+v(Number(BigInt(r)**BigInt(f)+1n),q),0)+Number(q===5)+v(p*p+1,q)<=e);if(ok&&!admissible(bound(F,true,p),true))forced.push(p);}
if(!forced.length)throw Error("reserve unclosed");rounds.push(forced);for(const p of forced)F.set(p,2);}
const final=ceil(b*(K+1n),K).toString(),old=P.filter(p=>p>=17&&p<=1013&&v(p*p+1,5)===1&&!v(p*p+1,3)&&!v(p*p+1,7)),candidates=[],excluded=[],survivors=[],higher=[];
for(const p of P){if(p*p>=Number(K))break;if(F0.has(p))continue;for(let e=2,c=p*p;c<Number(K);e++,c*=p){if(v(c+1,5)!==1||v(c+1,3)||v(c+1,7))continue;if(e!==2){higher.push([p,e]);continue;}candidates.push(p);const G=new Map(F0);G.set(p,2);if(!admissible(bound(G,false),false))excluded.push(p);else survivors.push(p);}}
if(old.length!==69||candidates.length!==33||higher.length||survivors.length!==29||JSON.stringify(excluded)!=="[47,73,83,317]")throw Error("candidate mismatch");
const extra=[];for(const r of [337,353,433]){const G=new Map(F0);G.set(r,2);let steps=[],u;while(true){u=bound(G,false);if(!admissible(u,false))break;let forced=[];for(const p of rounds.flat()){if(G.has(p))continue;if(!admissible(bound(G,false,p),false))forced.push(p);}if(!forced.length)throw Error("refinement unclosed");steps.push(forced);for(const p of forced)G.set(p,2);}extra.push({r,steps,upper:u.toString()});}
return {old:old.length,K:Number(K),rounds,finalUpperScaled:final,scale:S.toString(),checks,candidates,excluded,extra,survivors:survivors.filter(p=>![337,353,433].includes(p))};
}
function finite16(){
const C=50000,a=16;let nodes=0,pruned=0,terminal=0,overshoot=0,unresolved=0,exact=0;
const pow=(p,e)=>BigInt(p)**BigInt(e);
function factor(n){let r=new Map;for(let d=2;d*d<=n;d+=(d===2?1:2)){let k=0;while(n%d===0){n/=d;k++;}if(k)r.set(d,k);}if(n>1)r.set(n,1);return r;}
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;}
const add=(x,y)=>{const z=new Map(x);for(const [p,e] of y)z.set(p,(z.get(p)||0)+e);return z;};
const base=new Map([[2,a],[3,1],[5,1],[7,1],[13,1],[11,2]]),fits=(S,F)=>[...F].every(([p,e])=>(S.get(p)||0)<=e+(p===2?1:0));
let supply=new Map(),U=1n,V=1n;for(const [p,e] of base){let c=pow(p,e);supply=add(supply,factor(Number(c+1n)));if(p!==2){U*=c+1n;V*=c;}}
if(!fits(supply,base)||!prime(65537))throw Error("initial");let Z=[];for(let p=3;p*p<=C;p+=2)if(prime(p)&&!base.has(p))for(let e=2,c=p*p;c<=C;e++,c*=p){let s=factor(c+1);if(fits(add(supply,s),base))Z.push([c,p,e,s]);}Z.sort((x,y)=>x[0]-y[0]);
const tn=2n**17n,td=2n**16n+1n,reaches=(u,v)=>u*td>=v*tn,large=BigInt(C+1);
function crude(u,v,j,b){for(let k=0;k<b;k++){let c=j+k<Z.length?BigInt(Z[j+k][0]):large;u*=c+1n;v*=c;}return reaches(u,v);}
function dfs(i,S,F,u,v){nodes++;const b=a+1-(S.get(2)||0);if(b<0||!fits(S,F)){pruned++;return;}if(reaches(u,v)){if(u*td===v*tn&&[...F].every(([p,e])=>(S.get(p)||0)===e+(p===2?1:0))&&[...S].every(([p])=>F.has(p)))exact++;else overshoot++;return;}const missing=[...S].filter(([p])=>!F.has(p));if(missing.length>b){pruned++;return;}if(!crude(u,v,i,b)){pruned++;return;}let ul=u,vl=v;for(const [p,e] of missing){let c=pow(p,Math.max(2,e));if(c<large)c=large;ul*=c+1n;vl*=c;}for(let k=missing.length;k<b;k++){ul*=large+1n;vl*=large;}terminal++;if(reaches(ul,vl))unresolved++;for(let j=i;j<Z.length;j++){const [c,p,e,s]=Z[j];if(!crude(u,v,j,b))break;if(F.has(p)||e<(S.get(p)||0))continue;let nF=new Map(F);nF.set(p,e);let nS=add(S,s);if(!fits(nS,nF))continue;dfs(j+1,nS,nF,u*BigInt(c+1),v*BigInt(c));}}
dfs(0,supply,base,U,V);if(unresolved||exact)throw Error("unclosed a16");return{C,candidates:Z.length,nodes,pruned,terminal,overshoot,unresolved,exact};
}
console.log(JSON.stringify({a16:finite16(),supplier:fourReplay()}));
