/* Candidate-only Appendix Q.3/R.4 integer dispatch.  Original 296-form
 * actual Lean table (V24Widths1137.forms), unchanged. No rank claim. */
const fs=require('fs'),path=require('path');
const base=process.env.H3_RESTORE_WORKSPACE||path.dirname(__dirname);
const src=path.join(base,'h3-dot-parent-restores/H3_V24_Direct1146/src/V24Widths1137.lean');
const forms=[...fs.readFileSync(src,'utf8').matchAll(/^\s*\((\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+)\)[,\]]/gm)].map(m=>m.slice(1).map(Number));
if(forms.length!==296)throw Error('canonical list changed: '+forms.length);
const source=JSON.parse(fs.readFileSync(path.join(__dirname,'FA-Hall738-left.json')));
const hist=fs.readFileSync(path.join(base,'h3-dot-parent-restores/H3_V24_Direct1189/numeric/remaining673.csv'),'utf8').trim().split('\n').slice(1).map(x=>x.split(',').map(Number));
const histset=new Set(hist.map(x=>[x[0],x[1],x[3]].join(',')));
const D=source.filter(v=>v[2]>=2*v[5]-5);
function bad(a,b,c,r,E,L,k,t){
  for(let w=1;w<L;w++){
    const m=L-w;
    const delta=w>=2*(t-2)?0:Math.max(0,t-2-Math.max(0,b-1-m));
    if(delta>m)throw Error('invalid delta');
    const ell=Math.min(k,1+Math.floor(w/2));
    const dk=Math.max(0,k-1-Math.max(0,b-1-m));
    const lo=Math.max(1,Math.ceil((1+(r-E-c+w)*w)/(c-w)));
    for(let g=lo;g<=Math.min(E-L,(t-1)*w);g++){
      const p=w+g,dd=Math.max(0,1+r*w-c*p);
      if(dd+g*(m-delta)>w*(E-p))continue;
      const B1=p*(k*(k-1)-ell*(ell-1)),B2=k*(k-1)*Math.min(g-Math.ceil(g/(t-1)),Math.max(0,E-2*L+2)),B3=p*k*dk;
      if(dd+k*m*g<=p*(E-p)+Math.min(B1,B2,B3))return {w,g,p,D:dd};
    }
  }
  return null;
}
function check(v){
  let [a,b,c,r,E,L]=v,d=E-L;
  if(c!==Math.floor(r*L/E)||E<=3*b||c<2*L-5||a<13||a>24||b>64)throw Error('window formula');
  let kind=b<=34?'R4':'Q3';
  if(2*r%a===0||2*r%b===0)return {kind,tag:'th686'};
  if(4*d<=5*L)return {kind,tag:'th718'};
  if(kind==='Q3'&&a===24&&b===35&&E===285)return {kind,tag:'th767'};
  let t=2;while(t*(L-t+1)<E)t++;
  let rejects=[],witnesses=[];
  for(let k=4;k<=10;k++){
    let w=bad(a,b,c,r,E,L,k,t);
    if(w){witnesses.push({k,...w});continue;}rejects.push(k);
    if(kind==='Q3'&&k===8&&((a===23&&b===37&&E===292)||(a===24&&b===37&&E===301)))return {kind,tag:'special',k,t,rejects,witnesses};
    let B=b-k,H=Math.ceil(E/B),P0=H+(H-1)*Math.max(0,k-H),T=Math.floor(B/H);
    if(T>=k&&(a-P0)*T>=(a-1)*k)return {kind,tag:'first30',k,t,B,H,P0,T,rejects,witnesses};
    for(let i=0;i<(kind==='Q3'?200:296);i++){
      let [aa,kk,n,HH,l,h,u,z]=forms[i];if(aa!==a||kk!==k)continue;
      let B=b-k*n,C=E-k*HH;if(B<0||C<0)continue;
      let x=z*B-u*C,y=l*C-h*B;if(x<0||y<0)continue;
      if(k*n+x*l+y*u!==b||k*HH+x*h+y*z!==E||l*z-u*h!==1)throw Error('width decomposition');
      return {kind,tag:'table',k,t,i,n,HH,l,h,u,z,x,y,rejects,witnesses};
    }
  }
  return {kind,tag:histset.has([a,b,r].join(','))?'R5_remaining673':'unresolved',t,rejects,witnesses};
}
let count={},rows=[],left=[];
for(let v of D){let q=check(v);rows.push({a:v[0],b:v[1],c:v[2],r:v[3],E:v[4],...q});let key=q.kind+'_'+q.tag;count[key]=(count[key]||0)+1;if(q.tag==='unresolved'||q.tag==='R5_remaining673')left.push(v);}
fs.writeFileSync(path.join(__dirname,'FA-Q3R4-high-dispatch.json'),JSON.stringify(rows));
fs.writeFileSync(path.join(__dirname,'FA-Q3R4-high-left.json'),JSON.stringify(left));
const result={source:source.length,high:D.length,counts:count,left:left.length};
fs.writeFileSync(path.join(__dirname,'FA-Q3R4-high-summary.json'),JSON.stringify(result,null,2));console.log(result);
