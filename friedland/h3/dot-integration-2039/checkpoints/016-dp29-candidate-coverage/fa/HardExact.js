/*
Exact finite arithmetic equivalent to ActualHardThreePhysical, PencilWideGate,
PencilOddGate2320, PencilMatchingGate2342 as extracted by literature lane.
Formal HardFinite.lean equivalence remains to be checked with restored imports.
Positive exclusion can be certified by the literal branch/t/u witness.
*/
const fs=require('fs'),path=require('path');
const dir=__dirname, data=JSON.parse(fs.readFileSync(path.join(dir,'FA-survivors-portable.json'),'utf8'));
const sub=(a,b)=>Math.max(0,a-b),div=(a,b)=>b===0?0:Math.floor(a/b);
function pencil(a,b,c,r){
 if(a>b)return null;
 let L=sub(a+b,2),slots=Math.min(a,div(r,div(c,2)));
 if(c>=2&&c%2===0&&slots>=3&&2*a*b<=2*r+slots*L)return {type:'even',slots};
 if(c%2!==1)return null;
 for(let t=3;t<=a;t+=2){
  if(2*a*b>2*r+t*L)continue;
  for(let u=0;u<=a;u++){
   if(div(c,2)*t+u<=r&&sub(a,u)*sub(b,u)<=sub(r,u))return {type:'odd',t,u};
  }
 }
 if(c>=3)for(let t=3;t<=a;t+=2){
  if(2*a*b>2*r+t*L)continue;
  for(let u=0;2*u<=a;u++){
   if(div(sub(c,3),2)*t+3*u<=r&&a*b<=r+u*L)return {type:'mixed',t,u};
  }
 }
 return null;
}
function hard(a,b,c,r){
 const L=sub(a+b,2),E=sub(a*b,div(a*b*c+L+c-1,L+c));
 if(E%a===0)return {type:'mod_a'};
 if(E%b===0)return {type:'mod_b'};
 for(let [i,axes] of [[0,[a,b,c]],[1,[a,c,b]],[2,[b,c,a]]]){
  let p=pencil(...axes,r);if(p)return {...p,perm:i,axes};
 }
 return null;
}
const seen={},left=[],rows=[];
for (const v of data){
 let p=hard(...v.slice(0,4));let k=p?p.type+(p.perm===undefined?'':'_'+p.perm):'hard_true_numeric';seen[k]=(seen[k]||0)+1;
 if(!p)left.push(v);
 rows.push(v.concat([k,JSON.stringify(p)]).join('\t'))
}
fs.writeFileSync(path.join(dir,'FA-hard-checked.tsv'),'a\tb\tcHigh\tr\tE\tL\tcLow\tgcd(a,r)\tstatus\twitness\n'+rows.join('\n')+'\n');
fs.writeFileSync(path.join(dir,'FA-hard-survivors.json'),JSON.stringify(left));
console.log(JSON.stringify({n:data.length,stats:seen,left:left.length,firstByR:left.sort((a,b)=>a[3]-b[3]||a[0]-b[0]||a[1]-b[1]).slice(0,20)},null,2));
module.exports={pencil,hard};
