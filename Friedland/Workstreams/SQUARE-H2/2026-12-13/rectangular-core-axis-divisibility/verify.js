// node verify.js /path/to/open-math-research
const fs=require('fs'), crypto=require('crypto'), path=require('path');
const base="Friedland/Workstreams/SQUARE-H2/2026-12-13/";
const sources=[["coordinate-core-torus-unification/audit.json","0f4e05ca808cab0a26840831ba07f45af23315e8"],["first-axis-core-packet-unification/audit.json","977c5a011d0b616791e8111e83b9aef834512851"],["literal-anchor-core-extension/audit.json","a7cbfc3000679ae472fbd8bc0f05ae2ba39fc4cb"]];
function check(rows){
 const ceil=(x,y)=>Math.floor((x+y-1)/y);
 const gate=(A,B,C,r)=>{const q=Math.floor(r/A),k=r%A,b=B-2*q,c=C-2*q,d=A-b-c-2;return q>=1&&b>=0&&c>=0&&k<=b*c&&d>=0&&q*d>=b*c-k?{A,B,C,r,q,k,b,c,d}:null};
 const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
 assert(rows.length===107&&new Set(rows.map(x=>x.join(","))).size===107,"profiles");
 let old=[],extra=[],remaining=[],cells=0,labels=0;
 function audit(g){
  const {A,q,k,b,c,d}=g;
  for(let i=0;i<A;i++){
   let targets=[];for(let j=0;j<b;j++)for(let l=0;l<c;l++)if(j*c+l>=k)targets.push([j,l]);
   let used=0;for(let t=0;t<q;t++){
    const border=new Set();const put=(j,l)=>border.add(j+","+l);
    // The two private coordinates for each head are indexed b,b+1 and c,c+1 locally.
    for(let j=0;j<b+2;j++)for(let l=0;l<c+2;l++)if((j>=b||l>=c)&&j!==b&&l!==c)put(j,l);
    assert(border.size===b+c+1,"private count");
    const n=Math.min(d,targets.length-used);assert(n>=0&&border.size+n<=A-1,"own label capacity");
    let selected=new Set(border);for(let u=0;u<n;u++){let [j,l]=targets[used++];put(j,l);selected.add(j+","+l)}
    assert(selected.size===b+c+1+n,"duplicate target");labels+=selected.size;
    cells+=2*b+2*c+4;
   }
   assert(used===targets.length,"core coverage");cells+=b*c;
  }
 }
 for(const [a,m] of rows){const r=ceil(a*m*m,a+2*m-2);let x=gate(a,m,m,r),y=gate(m,a,m,r);if(x){old.push([a,m,r]);audit(x)}else if(y){extra.push([a,m,r]);audit(y)}else remaining.push([a,m]);}
 let familyChecks=0;
 for(let s=4;s<=1000;s++){
   let a=2*s,m=(s-1)**2,r=(s-1)*m;
   assert(r===ceil(a*m*m,a+2*m-2)&&gate(m,a,m,r),"even family");
   a=2*s+1;m=s*(2*s-1);r=s*m;
   assert(r===ceil(a*m*m,a+2*m-2)&&gate(m,a,m,r),"odd family");
   familyChecks+=2;
 }
 return {profiles:rows.length,old,extra,remainingCount:remaining.length,coveredCells:cells,assignedLabels:labels,familyChecks};
}
const rows=[];for(const [p,sha] of sources){const b=fs.readFileSync(path.join(process.argv[2]||'.',base,p));const h=crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');if(h!==sha)throw Error('blob mismatch '+p);const o=JSON.parse(b);rows.push(...(o.profiles??o.passed).map(({a,m})=>[a,m]));}console.log(JSON.stringify(check(rows),null,2));
