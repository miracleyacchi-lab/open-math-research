// Deterministic exact regression; synthetic labels are not H2 witnesses.
function replay(){
const C={chains:0,chainCongruences:0,chainLowerBounds:0,targetedDrops:0,independentCongruences:0,componentGaps:0,exactProducts:0,sourceRows:0,sourcePrefixes:0,knownUPN:0,bootstrapSteps:0,outsideCaps:0,marginChecks:0};
const pow=h=>1n<<BigInt(h);
function ok(a){if(!a)throw Error("assertion");}
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a;};
const rat=(n,d=1n)=>{let g=gcd(n,d);return [n/g,d/g]};
const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]);
const sub=(a,b)=>rat(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const eq=(a,b)=>a[0]*b[1]===a[1]*b[0];
const cap=(m,v)=>(8n*BigInt(Math.max(1,m))*v)**(pow(m)-1n);
const gap=(m,v)=>[1n,2n*v*cap(m,v)];
let seed=1052;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
function chain(Q,k,P,H,targeted=false){
const d=Q-pow(k),ds=[d],m=P.length;let B=0n,S=0,prev=1n;
for(let i=0;i<m;i++){let h=H[i],dn=pow(h)*ds[i]-Q/P[i];ds.push(dn);S+=h;B=B*pow(h)*(P[i]/prev)+1n;prev=P[i];ok(P[i]*dn+B*d===pow(S)*P[i]*d-B*pow(k));ok((P[i]*dn+B*d)%pow(Math.min(k,S))===0n);C.chainCongruences++;}
C.chains++;
if(ds.some(x=>x<=0n)||ds[m]>=Q)return;
for(let i=0;i<m;i++)ok(ds[i]<Q);
const theta=d*P[0]*P[0];
if((pow(H[0])*P[0]-1n)*d<=pow(k)||pow(k)<pow(20)*theta**5n)return;
for(let i=1;i<=m;i++){ok(ds[i]*theta**BigInt(i)*pow(4*i)>=pow(k));C.chainLowerBounds++;if(targeted&&i>1&&2n*ds[i]<ds[i-1]){ok(P[i-1]*pow(H[i-1])*ds[i-1]<2n*Q);C.targetedDrops++;}}
}
for(let i=0;i<2400;i++){
let k=64+rnd(150),m=1+rnd(3),P=[],H=[],p=1n;
for(let j=0;j<m;j++){p*=BigInt(1+2*rnd(7));P.push(p);}
let c=pow(k)/p+1n;if(c%2n===0n)c++;
let Q=p*c,d=Q-pow(k);
for(let j=0;j<m;j++){let h=d>0n?Math.max(1,(Q/P[j]/d).toString(2).length+rnd(2)):1;H.push(h);d=pow(h)*d-Q/P[j];}
chain(Q,k,P,H);
}
for(let k=64;k<=320;k++)chain(pow(k)+13n,k,[1n,1n,1n],[k-3,1,3],true);
for(let i=0;i<2000;i++){let m=1+rnd(3),P=1n,S=0,R=1n,hs=[];for(let j=0;j<m;j++){let b=BigInt(1+2*rnd(31)),h=1+rnd(40);P*=b;S+=h;hs.push(h);R*=pow(h)*b-1n;}let Q=P*BigInt(1+2*rnd(2000)),k=Q.toString(2).length-1,d=Q-pow(k),dn=Q/P*R-pow(k+S);ok((P*dn-(m%2?-d:d))%pow(Math.min(k,...hs))===0n);C.independentCongruences++;}
for(let i=0;i<2500;i++){let m=rnd(7),f=[1n,1n],P=1n;for(let j=0;j<m;j++){let t=BigInt(2+rnd(1000));P*=t;f=mul(f,[t+1n,t]);}if(!lt([2n,1n],f)){ok(P<=cap(m,f[1]));C.exactProducts++;}let T=rat(BigInt(2+rnd(40)),BigInt(1+rnd(25)));if(lt([2n,1n],T)||!lt(f,T))continue;ok(!lt(sub(T,f),gap(m,T[1])));C.componentGaps++;}
function factor(n){let m=new Map();for(let p=2n;p*p<=n;p+=p===2n?1n:2n){while(n%p===0n){m.set(p,(m.get(p)||0)+1);n/=p;}}if(n>1n)m.set(n,(m.get(n)||0)+1);return m;}
const examples=[[[2n,1],[3n,1]],[[2n,2],[3n,1],[5n,1]],[[2n,1],[3n,2],[5n,1]],[[2n,6],[3n,1],[5n,1],[7n,1],[13n,1]],[[2n,18],[5n,4],...[3n,7n,11n,13n,19n,37n,79n,109n,157n,313n].map(p=>[p,1])]];
for(const E of examples){
let n=1n,sigma=1n,ex=new Map(E),S=E.filter(([p,e])=>p===2n||e>=2).map(([p])=>p);
for(const [p,e] of E){let t=p**BigInt(e);n*=t;sigma*=t+1n;}ok(sigma===2n*n);C.knownUPN++;
if(S.length<2)continue;
let owner=new Map(),children=new Map(),forest=new Map(S.map(s=>[s,[]]));
for(const [p,e] of E){let m=factor(p**BigInt(e)+1n);children.set(p,m);for(const [r,v] of m){ok(ex.has(r));if(!S.includes(r)){ok(v===1&&!owner.has(r));owner.set(r,p);}}}
for(const [p] of E){if(S.includes(p))continue;let r=p;while(!S.includes(r))r=owner.get(r);forest.get(r).push(p);}
let source=[],Tprod=[1n,1n];
for(const b of S){let W=new Map(S.map(s=>[s,0]));for(const p of [b,...forest.get(b)]){for(const [r,v] of children.get(p))if(S.includes(r))W.set(r,W.get(r)+v);C.sourceRows++;}
let Z=ex.get(b)-W.get(b),A=1n;ok(Z>=1);for(const [r,w] of W)if(r!==b)A*=r**BigInt(w);let T=rat(A,b**BigInt(Z));ok(lt([1n,1n],T)&&lt(T,[2n,1n]));Tprod=mul(Tprod,T);let f=[1n,1n],k=Z,Q=A;
for(const p of [...forest.get(b)].sort((x,y)=>x<y?-1:1)){let h=children.get(p).get(b)||0,B=1n;for(const [r,v] of children.get(p))if(r!==b)B*=r**BigInt(v);ok(Q%B===0n);Q=Q/B*p;k+=h;f=mul(f,[p+1n,p]);ok(eq(div(T,f),rat(Q,b**BigInt(k)))&&Q>b**BigInt(k));C.sourcePrefixes++;}
ok(Q===b**BigInt(ex.get(b))+1n&&k===ex.get(b));source.push({b,Z,T,f,scale:b**BigInt(k)});
}
ok(eq(Tprod,[2n,1n]));
let binary=source.find(s=>s.b===2n),out=E.filter(([p])=>p!==2n&&!forest.get(2n).includes(p)),f=[1n,1n],P=1n;
for(const [p,e] of out){let t=p**BigInt(e);P*=t;f=mul(f,[t+1n,t]);}
ok(eq(f,div([2n,1n],binary.T))&&out.length<=binary.Z+1&&P<=cap(out.length,f[1]));C.outsideCaps++;
let rest=[...source],T=[2n,1n];while(rest.length){let f=[1n,1n];for(const s of rest)f=mul(f,s.f);let m=rest.reduce((n,s)=>n+forest.get(s.b).length,0),g=gap(m,T[1]);ok(!lt(sub(T,f),g));let s=rest.reduce((a,b)=>a.scale<b.scale?a:b);ok(s.scale<=(2n*BigInt(rest.length)*g[1])**2n);T=div(T,s.T);rest=rest.filter(r=>r!==s);C.bootstrapSteps++;}
}
for(const x of [1000000n-2n*82001n-5000n,1000000n-5n*92001n,1000000n-3n*92001n-716000n,1000000n-82001n-200000n-716000n,918000n*872n-800000000n,716000n*100n-82000n*872n]){ok(x>0n);C.marginChecks++;}
ok(C.targetedDrops===257);return C;
}
const a=replay(),b=replay();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('non-deterministic');console.log(JSON.stringify(a));
