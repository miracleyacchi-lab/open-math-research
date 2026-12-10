// node audit.mjs path/to/EvenLiteral810.lean
import {readFileSync} from 'node:fs';
const src=readFileSync(process.argv[2],'utf8');
function arrays(t){return Object.fromEntries([...t.matchAll(/(\w+)\s*:=\s*#\[([\d,\s-]+)\]/g)].map(m=>[m[1],m[2].split(',').map(Number)]))}
function mod(x){return ((x%1009)+1009)%1009}
function inverse(a){let x=1,e=1007;while(e){if(e&1)x=x*a%1009;a=a*a%1009;e>>=1}return x}
function column(L,D,b,c){let A=new Int32Array(200);let t,arm,u;
 if(c<31*22){t=Math.floor(c/22);arm=c%22;}else{t=Math.floor((c-31*22)/31);u=(c-31*22)%31;arm=-1;}
 const x=(t,i)=>L.owners[t]===b?D.rx[2*L.groups[t]+i]:L.owners[t]===b+1?L.scales[t]*D.sx[2*L.groups[t]+i]:0;
 for(let i=0;i<2;i++)for(let j=0;j<10;j++)for(let k=0;k<10;k++){
 let z=0;
 if(arm>=0&&arm<2){if(i===arm)z=D.yy[t*10+j]*D.zz[t*10+k]}
 else if(arm>=2&&arm<12){if(L.owners[t]===b&&j===arm-2)z=x(t,i)*D.zz[t*10+k]}
 else if(arm>=12){if(L.owners[t]===b&&k===arm-12)z=x(t,i)*D.yy[t*10+j]}
 else if(L.owners[t]===b+1&&L.owners[u]===b+1&&L.groups[t]===L.groups[u])z=(x(t,i)-x(u,i))*D.yy[u*10+j]*D.zz[t*10+k];
 A[i*100+j*10+k]=mod(z)
 }
 return A
}
function transpose(cs){return Array.from({length:200},(_,i)=>Int32Array.from(cs.map(c=>c[i])))}
function verify(L,D,b){
 if(D.columns.length!==200||D.pivots.length!==200||new Set(D.columns).size!==200)throw Error("array length");
 const B=transpose(D.columns.map(c=>column(L,D,b,c)));let det=1;
 for(let k=0;k<200;k++){const p=D.pivots[k];if(p<k||p>=200)throw Error("pivot range");[B[k],B[p]]=[B[p],B[k]];const q=B[k][k];if(!q)throw Error("pivot zero");if(p!==k)det=mod(-det);det=mod(det*q);const iq=inverse(q);for(let j=0;j<200;j++)B[k][j]=B[k][j]*iq%1009;for(let i=k+1;i<200;i++){const z=B[i][k];if(z)for(let j=0;j<200;j++)B[i][j]=mod(B[i][j]-z*B[k][j])}}
 const F=transpose(D.columns.map(c=>column(L,D,b,c)));
 for(let k=0;k<200;k++){let p=D.pivots[k];[F[k],F[p]]=[F[p],F[k]];for(let i=k+1;i<200;i++){let z=F[i][k];if(z)for(let j=0;j<200;j++)F[i][j]=mod(F[k][k]*F[i][j]-z*F[k][j])}}
 for(let i=0;i<200;i++){if(!F[i][i])throw Error("zero diagonal");for(let j=0;j<i;j++)if(F[i][j])throw Error("not triangular")}
 return det
}
const L=arrays(src.slice(src.indexOf('def layout'),src.indexOf('def d0')));
const expected=[203,222,630,279];
for(let b=0;b<4;b++){const start=src.indexOf('def d'+b+' : Data'); const end=src.indexOf('set_option',start);const D=arrays(src.slice(start,end));const det=verify(L,D,b);if(det!==expected[b])throw Error('det mismatch');console.log(b,det);}
