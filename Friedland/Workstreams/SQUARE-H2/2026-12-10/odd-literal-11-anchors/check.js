// Independent fixed-order replay of a generated Lean literal source.
// Usage: node check.js a m r path/to/OddLiteral...lean
const fs=require('node:fs');
const [a,m,r]=process.argv.slice(2,5).map(Number),src=fs.readFileSync(process.argv[5],'utf8');
const p=1009,n=a*m*m,w=a+2*m,d=r*w;
const read=name=>src.match(new RegExp("private def "+name+" : Array [^=]+:= #\\[([^\\]]+)\\]"))[1].match(/\d+/g).map(Number);
const F=read("factors"),S=read("selected"),C=read("rowOrder"),I=read("rowInverse");
const ok=(v,msg)=>{if(!v)throw Error(msg)};
ok(r===Math.ceil(n/(w-2))&&F.length===d&&F.every(x=>x>=0&&x<2*n+1),"factors");
ok(S.length===n&&new Set(S).size===n&&S.every(x=>x>=0&&x<d),"selected");
ok(C.length===n&&I.length===n&&C.every((x,i)=>I[x]===i)&&I.every((x,i)=>C[x]===i),"permutation");
const mod=x=>((x%p)+p)%p;
const val=(c,j)=>{const t=Math.floor(c/w),q=c%w,i=Math.floor(j/(m*m)),y=Math.floor(j/m)%m,z=j%m,o=t*w;return q<a?(q===i?F[o+a+y]*F[o+a+m+z]:0):q<a+m?(q-a===y?F[o+i]*F[o+a+m+z]:0):(q-a-m===z?F[o+i]*F[o+a+y]:0)};
const B=S.map(c=>{const R=new Map();C.forEach((j,k)=>{const v=mod(val(c,j));if(v)R.set(k,v)});return R});
let count=0,diag=1;
for(let s=0;s<n;s++){const P=B[s],v=P.get(s);ok(v,"pivot");for(let i=s+1;i<n;i++){const R=B[i],z=R.get(s);if(!z)continue;count++;const T=new Map();for(const j of new Set([...R.keys(),...P.keys()])){const u=mod(v*(R.get(j)||0)-z*(P.get(j)||0));if(u)T.set(j,u);}B[i]=T;}}
for(let i=0;i<n;i++){ok(B[i].get(i),"diag");diag=mod(diag*B[i].get(i));for(const j of B[i].keys())ok(j>=i,"lower");}
console.log(JSON.stringify({a,m,r,n,d,selected_row_updates:count,fraction_free_diagonal_product_mod_1009:diag}));
