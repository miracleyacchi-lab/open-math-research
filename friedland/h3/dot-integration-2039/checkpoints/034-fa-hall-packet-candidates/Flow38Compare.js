/*
Compare literal Flow38.accept (existing exact theorem) with V24 7.38 h2/s2.
The u5 seats and nativeZ formulas are taken from the actual source usage
Two38.packets / AnyLocal28.gridAny28; direct original-definition confirmation
still required where old source object is not yet extracted.
No positive result is counted as accepted until Lean establishes accept.
*/
const fs=require('fs'),path=require('path'),dir=__dirname;
const all=fs.readFileSync(path.join(dir,'FA-Hall738-paper-candidates.tsv'),'utf8').trim().split('\n').slice(1).map(l=>JSON.parse(l.split('\t').at(-1)));
const arr=all.filter(x=>x.h===2&&x.s===2);
function cmp(p){
 const {a,b,c,r,M,d,K,ell,N,X,sg,S,Z}=p,m=Math.floor(r/a),idx=i=>(i%a+a)%a,sub=(a,b)=>Math.max(0,a-b);
 if(!X.every(x=>x>=0))return {why:'signed_only'};
 const z=Array.from({length:a},(_,i)=>Z[idx(i+2)]);
 let y=Array(a).fill(0),seed=0;for(let i=0;i<a;i++)seed=sub(seed+S[i],z[i]);let last=seed;
 for(let i=0;i<a;i++){last=sub(last+S[i],z[i]);y[i]=last}
 let bad=[];
 if(b>2*m||m+1>b)bad.push('m_bounds');
 if(d.some((x,i)=>2*x+1>ell[idx(i+2)]||2*x+1>ell[idx(i+3)]))bad.push('u5SeatFit');
 if(y.some((v,i)=>v+z[i]!==y[idx(i-1)]+S[i]||v>S[i]))bad.push('stage');
 if(d.some((x,i)=>!(0<x&&3*x+2<=M[i])))bad.push('owner3d+2');
 if(ell.some((l,g)=>l<1||N[g]>K[g]*l))bad.push('cells');
 if(ell.some((l,g)=>M[idx(g-2)]+M[idx(g-3)]+sub(l,1)*Math.max(d[idx(g-2)],d[idx(g-3)])+sg[g]>N[g]))bad.push('cash');
 return {why:bad.length?bad.join('+'):'literal_formula_candidate',y,z,seed};
}
let rows=[],cnt={},pass=[];
for(let p of arr){
 let q=cmp(p),k=q.why;cnt[k]=(cnt[k]||0)+1;
 rows.push([p.a,p.b,p.c,p.r,p.E,p.L,k,JSON.stringify(q)].join('\t'));
 if(k==='literal_formula_candidate')pass.push([p.a,p.b,p.c,p.r,p.E,p.L,q.y,q.z]);
}
fs.writeFileSync(path.join(dir,'FA-Hall38-vs-Flow38.tsv'),'a\tb\tcHigh\tr\tE\tL\tstatus\tdetail\n'+rows.join('\n')+'\n');
fs.writeFileSync(path.join(dir,'FA-Flow38-candidates.json'),JSON.stringify(pass));
console.log(JSON.stringify({paperH2S2:arr.length,formulaPass:pass.length,counts:cnt,sample:pass.slice(0,3)},null,2));
