/*
V24.tex §7.84 Lemma 7.38 / Appendix S.2(2) literal integer comparison.
This is a paper-applicability census only, NOT an unconditional Lean accepted theorem.
Use signed X_g as original; record separately if actual existing native Nat
quotient requires X_g>=0.  No replacements of Box193 guards.
*/
const fs=require('fs'),path=require('path'),dir=__dirname;
const D=[...JSON.parse(fs.readFileSync(path.join(dir,'FA-DP29-exact-cycle-0-500-left.json'))),...JSON.parse(fs.readFileSync(path.join(dir,'FA-DP29-exact-cycle-500-10081-left.json')))];
function make(a,b,c,r){
 const L=a+b-2,E=a*b-r,sig=r*L-c*E;
 const M=Array.from({length:a},(_,i)=>Math.floor((i+1)*r/a)-Math.floor(i*r/a));
 const d=M.map((x,i)=>x+M[(i+1)%a]-b);
 const K=M.map(x=>b-x),ell=d.map((_,g)=>c-b-d[(g+a-1)%a]);
 const N=d.map((_,g)=>r-b-d[(g+a-1)%a]),X=K.map((x,g)=>x*ell[g]-N[g]);
 const sg=M.map((_,g)=>Math.floor((g+1)*sig/a)-Math.floor(g*sig/a));
 const S=M.map((x,i)=>x*d[i]),Z=X.map((x,g)=>x+sg[g]);
 return {a,b,c,r,L,E,sig,M,d,K,ell,N,X,sg,S,Z};
}
function idx(i,a){return (i%a+a)%a}
function paperGate(m){
 const{a,b,c,r,L,E,sig,M,d,K,ell,N,X,sg,S,Z}=m;
 if(d.some(x=>x<1)||Z.some(x=>x<0)||Math.min(...ell)<1||Math.min(...K)<0||S.reduce((a,b)=>a+b,0)!==Z.reduce((a,b)=>a+b,0))return null;
 for(let h=2;h<=Math.min(10,a-2);h++){
  let n=M.map((x,i)=>Math.floor((x-h+1)/(d[i]+1)));
  if(n.some((x,i)=>x<h-1||x*Math.min(...ell)<M[i]))continue;
  for(let s=2;s+h<=a;s++){
   let good=true;
   for(let g=0;g<a;g++){
    let donors=Array.from({length:h},(_,j)=>idx(g-s-j,a));
    let need=donors.reduce((v,i)=>v+M[i],0)+Z[g]+(ell[g]-1)*Math.max(...donors.map(i=>d[i]));
    if(need>K[g]*ell[g]){good=false;break;}
   }
   if(!good)continue;
   outer:for(let p=0;p<a;p++){
    let need=0,have=0;
    for(let j=1;j<h;j++)have+=S[idx(p-j,a)];
    for(let len=1;len<=a-h;len++){need+=Z[idx(p+s+len-1,a)];have+=S[idx(p+len-1,a)];if(need>have){good=false;break outer}}
   }
   if(good)return {h,s,n};
  }
 }
 return null;
}
function paperAll(a,b,c,r){const m=make(a,b,c,r),p=paperGate(m);return p?{...p,nativeCells:m.X.every(x=>x>=0),...m}:null}
let rows=[],left=[],freq={},cnt={};
for(let v of D){
 let p=paperAll(...v.slice(0,4));
 if(!p){left.push(v);continue}
 let k=[p.h,p.s].join(',');freq[k]=(freq[k]||0)+1;cnt[p.nativeCells?'nativeCells':'signedOnly']=(cnt[p.nativeCells?'nativeCells':'signedOnly']||0)+1;
 rows.push(v.concat([p.h,p.s,p.nativeCells,JSON.stringify(p)]).join('\t'));
}
fs.writeFileSync(path.join(dir,'FA-Hall738-paper-candidates.tsv'),'a\tb\tcHigh\tr\tE\tL\tcLow\tgcd(a,r)\th\ts\tnativeCells\tproof_data\n'+rows.join('\n')+'\n');
fs.writeFileSync(path.join(dir,'FA-Hall738-left.json'),JSON.stringify(left));
console.log(JSON.stringify({n:D.length,positive:rows.length,left:left.length,freq,cnt},null,2));
module.exports={make,paperGate};
