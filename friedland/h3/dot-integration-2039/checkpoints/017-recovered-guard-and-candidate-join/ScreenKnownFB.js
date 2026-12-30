// Planning-only positive-witness screen for the exact original guards recovered from raw bodies.
const fs=require('fs'),{val}=require('./TriEvalMerged.js');
const rows=JSON.parse(fs.readFileSync('/tmp/h3-dot-fb-window/CandidateR2.json')),cnt={},left=[];
const hit=k=>cnt[k]=(cnt[k]||0)+1,div=(n,d)=>d?Math.floor(n/d):0,sub=(a,b)=>Math.max(a-b,0),ceil=(n,d)=>d?Math.floor((n+d-1)/d):0;
function pencil(a,b,c,r){
 if(a>b)return null;
 const L=sub(a+b,2),E=sub(a*b,r);
 if(c%2===0&&c>=2){let t=Math.min(a,div(r,div(c,2)));if(t>=3&&2*a*b<=2*r+t*L)return ['wide',t,0];return null;}
 if(c%2!==1)return null;
 let t=Math.max(3,ceil(2*E,L));if(!(t%2))t++;if(t>a)return null;
 let u=Math.min(a,sub(r,div(c,2)*t));
 if(div(c,2)*t+u<=r&&2*a*b<=2*r+t*L&&u<=a&&sub(a,u)*sub(b,u)<=sub(r,u))return ['odd',t,u];
 u=ceil(E,L);
 if(c>=3&&div(c-3,2)*t+3*u<=r&&2*a*b<=2*r+t*L&&2*u<=a&&a*b<=r+u*L)return ['mixed3',t,u];
 return null;
}
let st=Date.now();for(let i=0;i<rows.length;i++){
 let v=rows[i], [a,b,c,r,e]=v;
 if(e%a===0||e%b===0){hit('hard-mod');continue}
 let pp=pencil(a,b,c,r)||pencil(a,c,b,r)||pencil(b,c,a,r);
 if(pp){hit('hard-'+pp[0]);continue}
 if(val('Batch64.boxB',a,b,r)===false){hit('checked');continue}
 if(val('Flow66.passes',a,b,c,r)===true){hit('flow66');continue}
 if(val('Charge90.passes',a,b,c,r)===true){hit('charge90');continue}
 let paid=false;for(let j of [1,2,3,4,5,7,11])if(val('Cells92.Layout92.Gate92',j,b,c,a,r)===true){hit('charge92');paid=true;break}if(paid)continue;
 for(let j=0;j<=7;j++)if(val('Cells96.Layout96.Gate101',j,b,c,a,r)===true||val('Cells96.Layout96.Cap102',j,b,c,a,r)===true){hit('charge101');paid=true;break}if(paid)continue;
 left.push(v);if(i%10000===0)console.log('visited',i,'remaining so far',left.length,'ms',Date.now()-st,JSON.stringify(cnt));
}
fs.writeFileSync('/tmp/h3-dot-fb-window/CandidateR3-KnownScalar.json',JSON.stringify(left)); console.log({input:rows.length,cnt,remain:left.length,ms:Date.now()-st}); console.log('last3',[[25,25,125,452,173],[25,25,124,451,174],[27,27,154,545,184]].map(x=>left.some(y=>String(x)===String(y))));
