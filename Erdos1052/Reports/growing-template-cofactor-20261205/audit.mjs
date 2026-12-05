/* Exact finite regression for cofactor and growing-template bounds. */
function audit(){
 const ok=(v,m)=>{if(!v)throw Error(m)};
 const abs=x=>x<0n?-x:x;
 const pow=(x,y)=>BigInt(x)**BigInt(y);
 const sum=a=>a.reduce((s,x)=>s+x,0);
 const prod=a=>a.reduce((s,x)=>s*x,1n);
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 function isqrt(x){if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let b=(a+x/a)/2n;if(b>=a)return a;a=b}}
 const csqrt=x=>{let y=isqrt(x);return y*y===x?y:y+1n};
 const factors=x=>{let f=new Map();for(let p=2n;p*p<=x;p=p===2n?3n:p+2n){let e=0;while(x%p===0n){x/=p;e++}if(e)f.set(p,e)}if(x>1n)f.set(x,1);return f};
 const prime=x=>x>=2n&&factors(x).size===1&&factors(x).get(x)===1;
 const ord=p=>p!==2n&&p!==5n;
 function modpow(b,e,m){let r=1n,a=BigInt(b)%m,k=BigInt(e);while(k){if(k&1n)r=r*a%m;a=a*a%m;k>>=1n}return r}
 const evalp=(P,x)=>P.slice().reverse().reduce((s,c)=>s*x+c,0n);
 const norm=P=>P.reduce((s,c)=>s+abs(c),0n);
 function mul(a,b){let r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return r}
 function trim(P){while(P.length>1&&P[P.length-1]===0n)P.pop();return P}
 function lePower(p,b,v){if(v>=BigInt(p.toString(2).length))return true;return p<=pow(b,v)}
 const counts={dependent_profiles:0,dependent_source_hits:0,reducible_profiles:0,reducible_cofactor_checks:0,smooth_factor_values:0,smooth_factor_hits:0,synthetic_trees:0,encoding_checks:0,norm_checks:0,positive_brackets:0,actual_local_roots:0,actual_templates:0,large_scale_cases:0,linear_resultant_checks:0,source_inputs:0,source_admitted:0,aggregate_leaf_counts:0,integer_thresholds:0};
 let fixtures=[];
 for(const b of [2,5])for(let d=1;d<=3;d++)for(let s=-3;s<=3;s++)for(let h=0;h<=5;h++){
  let t=d*h-s;if(t<=0)continue;let v=pow(b,t)-1n;if(v>10000000000n)continue;
  for(const [p,e] of factors(v)){if(!ord(p)||e!==1)continue;let c=v/p;
   counts.dependent_profiles++;for(let n=1;n<=30;n++)if(modpow(b,n,p)===p-1n){
    ok(t%2===0,"even exponent");let x=pow(b,t/2);ok((x-1n)*(x+1n)===c*p&&x-1n<=c,"split");ok(p<=c+2n,"sharp dependent bound");counts.dependent_source_hits++;
   }
  }
 }
 const ps=[[-1n,1n],[-2n,1n],[-3n,2n],[1n,1n],[-1n,-1n,1n],[-2n,0n,1n]];
 for(const b of [2,5])for(let h=1;h<=7;h++){
  const x=pow(b,h);
  for(const P of ps){let v=abs(evalp(P,x));if(v===0n)continue;counts.smooth_factor_values++;for(const q of [2n,3n,5n,7n])while(v%q===0n)v/=q;if(v===1n)counts.smooth_factor_hits++}
  for(let i=0;i<ps.length;i++)for(let j=i;j<ps.length;j++){
   const f=abs(evalp(ps[i],x)),g=abs(evalp(ps[j],x));if(!f||!g||f*g>10000000000n)continue;counts.reducible_profiles++;
   for(const [p,e] of factors(f*g)){if(!ord(p)||e!==1)continue;const c=f*g/p;
    ok((f%p===0n&&c%g===0n)||(g%p===0n&&c%f===0n),"cofactor contains other factor");counts.reducible_cofactor_checks++;
   }
  }
 }
 let seed=1052;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 const rows=t=>[t,...t.ch.flatMap(rows)];
 function encode(t,b,L,js){
  let j=js.get(t)||0,delta=t.h-j*L,E=Math.max(0,-delta),P=Array(j+1).fill(0n);
  P[j]=pow(b,Math.max(0,delta))*pow(7-b,t.w);let p=pow(b,t.h)*pow(7-b,t.w),B=Math.abs(delta)+t.w,J=j;
  for(const child of t.ch){const r=encode(child,b,L,js);E+=r.E;P=mul(P,r.P);p*=r.p;B+=r.B;J+=r.J}
  P[0]-=pow(b,E);return {P:trim(P),E,B,J,p:p-1n}
 }
 function checkEncode(t,b,L,js){
  const r=encode(t,b,L,js),rr=rows(t),D=Math.max(1,r.J),K=4*r.B+D+4;
  ok(evalp(r.P,pow(b,L))===pow(b,r.E)*r.p,"encoding");counts.encoding_checks++;
  ok(rr.length<=r.B+r.J&&r.E<=r.B&&r.P.length-1===r.J&&norm(r.P)<=pow(b,K-4),"norm and degree");counts.norm_checks++;
  if(r.J){const has=t=>js.get(t)>0||t.ch.some(has);let v=t;while(v.ch.some(has))v=v.ch.find(has);const z=encode(v,b,L,js);ok(z.P[0]<0n&&evalp(z.P,pow(b,L))>0n,"deepest positive root");counts.positive_brackets++}
  return {...r,D,K}
 }
 for(let i=0;i<500;i++){
  const b=i%2?2:5,L=1+rand(7);
  function gen(d=0){let h=rand(15),w=rand(5);if(b===2&&h===0)h=1;if(b===5&&w===0)w=1;return {h,w,ch:Array.from({length:d<2?rand(3):0},()=>gen(d+1))}}
  const t=gen(),js=new Map(rows(t).map(v=>[v,Math.floor((v.h+Math.floor(L/2))/L)]));checkEncode(t,b,L,js);counts.synthetic_trees++
 }
 function forest(Q,b){
  const seen=new Set();
  function get(p){if(seen.has(p))throw Error("duplicate");seen.add(p);let f=factors(p+1n);if([...f].some(([q,e])=>ord(q)&&e!==1))throw Error("square");return {p,h:f.get(BigInt(b))||0,w:f.get(BigInt(7-b))||0,ch:[...f.keys()].filter(ord).map(get)}}
  try{let f=factors(Q);if([...f].some(([p,e])=>ord(p)&&e!==1))return null;let ts=[...f.keys()].filter(ord).map(get);if(prod([...seen].map(p=>p+1n))>=2n*prod([...seen]))return null;return ts}catch(e){return null}
 }
 function checkRoot(t,b,n,L,js){
  let r=checkEncode(t,b,L,js),{B,D,K,J,P,E,p}=r;
  ok(p===t.p&&modpow(b,n,p)===p-1n,"actual root");
  let U=4n*BigInt(K)+2n*csqrt(BigInt(n)*BigInt(K)),V=BigInt(D)*U+BigInt(K);
  if(J>0)ok(BigInt(L)<=U,"scale bound");
  ok(lePower(p,b,V)&&rows(t).every(v=>BigInt(v.h)<=V),"mass and height bound");
  counts.actual_templates++;
  if(J>0&&L>=K+2){
   counts.large_scale_cases++;ok(p*pow(b,E)*2n>=pow(b,J*L),"lower evaluation");
   let q=Math.floor((n+L/2)/L),rem=n-q*L;ok(2*Math.abs(rem)<=L,"balanced remainder");
   if(J===1&&q<100000){
    let a=P[1],d=-P[0];ok(a>0n&&d>0n,"positive linear root");let R=pow(b,Math.max(rem,0))*pow(d,q)+pow(b,Math.max(-rem,0))*pow(a,q);
    ok(R>0n&&R%p===0n,"linear resultant");ok(lePower(R,b,BigInt(2*q*K+Math.ceil(L/2)+1)),"resultant bound");counts.linear_resultant_checks++;
   }
   if(fixtures.length<15)fixtures.push({b,n,p:String(p),L,B,D,K});
  }
  return {B,D,K,U,V}
 }
 for(const b of [2,5])for(let n=1;n<=(b===2?18:11);n++){
  counts.source_inputs++;const ts=forest(pow(b,n)+1n,b);if(ts===null)continue;counts.source_admitted++;
  let maxB=0,maxD=1;
  for(const t of ts){
   counts.actual_local_roots++;
   for(let L=1;L<=8;L++){let js=new Map(rows(t).map(v=>[v,Math.floor((v.h+Math.floor(L/2))/L)]));let r=checkRoot(t,b,n,L,js);if(L===2){maxB=Math.max(maxB,r.B);maxD=Math.max(maxD,r.D)}}
  }
  let K=4*maxB+maxD+4,V=BigInt(maxD)*(4n*BigInt(K)+2n*csqrt(BigInt(n)*BigInt(K)))+BigInt(K);
  if(b===2){
   const leaves=ts.map(t=>rows(t).find(v=>v.ch.length===0)),pure=leaves.filter(v=>v.w===0);
   ok(pure.every(v=>prime(BigInt(v.h))&&BigInt(v.h)<=V)&&new Set(pure.map(v=>v.h)).size===pure.length,"distinct prime heights");
   ok(leaves.length-pure.length<=sum(ts.flatMap(rows).map(v=>v.w)),"mixed leaves charged")
  }else ok(ts.length<=sum(ts.flatMap(rows).map(v=>v.w)),"five root count");
  counts.aggregate_leaf_counts++;
 }
 for(const [b,n,L,p,leaf] of [[2,8190,13,16381n,8191n],[2,524286,19,1048573n,524287n],[5,12715657552,16,305175781249n,null]]){
  ok(prime(p)&&(!leaf||prime(leaf)),"prime fixture");
  let t=leaf?{p,h:1,w:0,ch:[{p:leaf,h:L,w:0,ch:[]}]}:{p,h:L,w:1,ch:[]};
  let js=new Map(rows(t).map(v=>[v,v.h===L?1:0]));checkRoot(t,b,n,L,js);counts.actual_local_roots++
 }
 for(let i=0;i<10000;i++){
  let D=1+rand(100),B=D+4+rand(1000),K=4*B+D+4,n=100*K+rand(1000000000);
  let V=BigInt(D)*(4n*BigInt(K)+2n*csqrt(BigInt(n)*BigInt(K)))+BigInt(K);
  ok(K<=5*B&&V*V<=9n*BigInt(D*D)*BigInt(n)*BigInt(K),"large-n envelope");
  ok(V<=30n*BigInt(D)*BigInt(B)+5n*BigInt(D)*csqrt(BigInt(n)*BigInt(B)),"high residual estimate");
  counts.integer_thresholds++
 }
 return {counts,fixtures}
}
const a=audit(),b=audit();if(JSON.stringify(a)!==JSON.stringify(b))throw Error('replay mismatch');console.log(JSON.stringify({...a,replayEqual:true},null,2));
