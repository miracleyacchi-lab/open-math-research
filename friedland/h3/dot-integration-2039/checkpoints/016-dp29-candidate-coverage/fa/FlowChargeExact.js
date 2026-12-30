/*
Exact arithmetic transcriptions of actual H3Flow66.{Free,Single,Double,room,
scale,light}, RectangularH3.Flow66.{quota,gate,passes}, Charge90, Charge92,
Charge101, Gates and finite table predicates from immutable raw object AST.
Formal comparison proof still required for adoption. Positive witnesses only
are used for prospective coverage, not existing accepted proof claims.
*/
const fs=require('fs'),path=require('path'),dir=__dirname,tri=require('./TriEvalFA.js');
const data=JSON.parse(fs.readFileSync(path.join(dir,'FA-hard-survivors.json')));
const sub=(a,b)=>Math.max(0,a-b),div=(a,b)=>b===0?0:Math.floor(a/b),ceil=(a,b)=>b===0?0:div(a+b-1,b);
const scale=(l,e,k)=>div(l+sub(e,l*k)%2,2),light=(l,e,k)=>div(sub(e,l*k)+1,2);
const room=(a,c,r,k,h,p)=>2*(k+h)+p<=a||2*r+c*(h+p)<=c*(a+1);
const quota=(a,c,r,k,h)=>Math.min(k,Math.max(sub(a,2*(k+h)),sub(sub(a+1,ceil(2*r,c)),h)));
const free=(a,b,c,r,l,e,k)=>c>=3&&a>=2&&a<=b&&k>=1&&k+1<a&&2*r<=c*a&&a*b<=r+e&&c*k<=r&&r<=c*(k+1)&&e+2*k<=l*(k+1)&&(e<=l*k||c*(2*k+1)<=2*r&&e<=l*k+2*k);
const single=(a,b,c,r,l,e,k,p)=>c>=3&&a>=2&&a<=b&&1<=p&&p<=k&&room(a,c,r,k,1,p)&&a*b<=r+e&&c*k<=r&&r<=c*(k+1)&&c*light(l,e,k)<=sub(r,c*k)*scale(l,e,k)&&k<scale(l,e,k)&&2*sub(scale(l,e,k),1)<=p*sub(p,1);
const double=(a,b,c,r,l,e,k,p)=>c>=3&&a>=2&&a<=b&&1<=p&&p<=k&&room(a,c,r,k,2,p)&&a*b<=r+e&&c*e<=r*l&&e%2===(k*l)%2&&c*k<=r&&r<=c*(k+2)&&2*l<=p*sub(p,1);
function flowGate(a,b,c,r){
 let l=sub(a+b,2),e=sub(a*b,r),k=div(r,c);
 if(free(a,b,c,r,l,e,k))return {gate:'Free',e,k};
 let p=quota(a,c,r,k,1);if(single(a,b,c,r,l,e,k,p))return {gate:'Single',e,k,p}
 for(let ee of [e,e+1])for(let kk of [k,sub(k,1)]){let p=quota(a,c,r,kk,2);if(double(a,b,c,r,l,ee,kk,p))return {gate:'Double',e:ee,k:kk,p};}
 return null;
}
const mask=z=>(1n<<BigInt(z+1))-1n;
const table=new Map();
function tab(name,k){
 let id=name+':'+k;
 if(!table.has(id)){
  let v=tri.val(name,k);
  if(typeof v!=='bigint')throw Error('raw table unknown:'+id);
  table.set(id,v);
 }
 return table.get(id);
}
function budget90(k,z){
 if(k<18||z>6*k+18)return false;
 if(k>=35)return true;
 let m=mask(z);return (tab('Cells87.Thick.T',sub(k,4))&m)===m;
}
function gate90(a,b,c,r){
 let l=sub(a+b,2),q=div(r,c),e=sub(a*b,r),z=div(l,2)+1;
 return c>=5&&a<=b&&2*r+23*c<=c*b&&2*r+c<=c*a&&q+23<=a&&c*e<=r*l&&budget90(q,z)&&budget90(q+1,z)&&(l%2===0&&e%2===1||c*light(l,e,q)<=sub(r,c*q)*scale(l,e,q));
}
const levels92=new Map([[1,[94,25]],[2,[66,23]],[3,[57,24]],[4,[49,23]],[5,[49,29]],[7,[45,39]],[11,[45,60]]]);
function gate92(beta,a,b,c,r){
 let l=sub(a+b,2),q=div(r,c),e=sub(a*b,r),z=div(l,2)+1,lv=levels92.get(beta);
 return c>=5&&a<=b&&2*r+(beta+9)*c<=c*b&&2*r<=c*(a+2)&&q+beta+9<=a&&c*e<=r*l&&lv!==undefined&&lv[0]<=q&&z<=2*q+lv[1]&&(l%2===0&&e%2===1||c*light(l,e,q)<=sub(r,c*q)*scale(l,e,q));
}
function full96(beta,k,z){
 if(beta>7||k<4)return false;
 if(k>=76)return 2*z+[10,12,19,28,34,40,55,56][beta]<=(beta+3)*sub(k,4);
 let m=mask(z);return (tab('Cells96.Thick.T'+(beta+4),sub(k,4))&m)===m;
}
function range96(beta,k,d,z){
 return k>=10&&2*(z+2)<=k*sub(k,1)&&full96(beta,k,z)&&full96(beta,k+1,z)&&(d!==2||full96(beta,k+2,z));
}
function gate101(beta,a,b,c,r){
 let l=sub(a+b,2),q=div(r,c),e=sub(a*b,r),z=div(l,2)+1;
 return c>=5&&a<=b&&2*r+(beta+5)*c<=c*b&&2*r+c<=c*a&&q+11<=a&&c*e<=r*l&&range96(beta,q,1,z)&&(l%2===0&&e%2===1||c*light(l,e,q)<=sub(r,c*q)*scale(l,e,q));
}
function cap102(beta,a,b,c,r){
 let l=sub(a+b,2),q=div(r,c);
 return c>=5&&a+2<=b&&2*r+(beta+6)*c<=c*b&&2*r+2*c<=c*a&&c*sub(a*b,r)<=r*l&&range96(beta,sub(q,1),2,l)&&range96(beta,q,2,l);
}
function first(v){
 let[a,b,c,r]=v;
 for(let [i,axes] of [[0,[a,b,c]],[1,[a,c,b]],[2,[b,c,a]]]){
  let p=flowGate(...axes,r);if(p)return {type:'Flow66',perm:i,axes,...p};
 }
 for(let [i,axes] of [[0,[a,b,c]],[1,[a,c,b]],[2,[b,c,a]]]){
  if(gate90(...axes,r))return {type:'Charge90',perm:i,axes};
 }
 for(let beta of levels92.keys())if(gate92(beta,b,c,a,r))return {type:'Charge92',beta};
 for(let beta=0;beta<=7;beta++){
  if(gate101(beta,b,c,a,r))return {type:'Charge101_Gate101',beta};
  if(cap102(beta,b,c,a,r))return {type:'Charge101_Cap102',beta};
 }
 return null;
}
let left=[],rows=[],cnt={};
for(let v of data){
 let p=first(v);let k=p?p.type:'unresolved';cnt[k]=(cnt[k]||0)+1;
 if(!p)left.push(v);
 rows.push(v.concat([k,JSON.stringify(p)]).join('\t'));
}
fs.writeFileSync(path.join(dir,'FA-flow-charge-checked.tsv'),'a\tb\tcHigh\tr\tE\tL\tcLow\tgcd(a,r)\tstatus\twitness\n'+rows.join('\n')+'\n');
fs.writeFileSync(path.join(dir,'FA-flow-charge-survivors.json'),JSON.stringify(left));
console.log(JSON.stringify({n:data.length,stats:cnt,left:left.length,tableCalls:table.size,firstByR:left.sort((a,b)=>a[3]-b[3]||a[0]-b[0]||a[1]-b[1]).slice(0,15)},null,2));
module.exports={flowGate,gate90,gate92,gate101,cap102};
