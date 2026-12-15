// Node.js, no dependencies. Exact integer operations under 2^53 on the fixed list.
// Regression of the global packing and source matching, not a tangent matrix or a proof.
"use strict";
const ok = b=>{ if(!b) throw Error("invariant"); };
const ceil=(x,y)=>Math.floor((x+y-1)/y);
const cases=[[410,28724,88636,100,2],[243,28922,41117,100,2],[253,27818,42310,100,2],[250,21078,31368,100,2],[224,96773,118698,100,2],[712,86382,322934,150,3],[567,84243,233630,150,3]];
let totalTemplates=0,totalBridges=0,tinySteps=0,remainder=0,boundary=0;
const run=([a,b,c,s,z])=>{
 const t=s+1,L=a+b-2,r=ceil(a*b*c,L+c),E=a*b-r,J=t*L-E,h=t-z,W=h*(h-1),T=W-2,H=J-W,q=Math.floor(L/J),R=L%J,G=J-z*R,U=t*c-r,m=ceil(U*R,J),p=U*q+m,A0=z*q*W+z*R+W;
 const M=Math.floor(U/z),e=U%z,X=e?(t-e)*(t-e-1)-W:0,Z=m,u=M+(e?1:0);
 const sigma=r*L-c*E;
 ok(Number.isSafeInteger(a*b*c+L+c)&&a>=4&&a<=b&&b<c&&c<(a-1)*(b-1)&&t<=a&&s>=50*z&&s*L<E&&J>t*(t-1)&&q>=1&&G>=12*z&&G<=(z*q+1)*W);
 ok(J-R>(q+1)*s*(s-1)&&sigma>=0&&sigma<L+c&&p<=c&&M-m>=4&&X<W);
 remainder+=+(e!==0);boundary+=+(G===(z*q+1)*W);
 const make=(n,fn)=>Array.from({length:n},(_,i)=>fn(i));
 const privateGroups=make(u,()=>[]),partner=Array(u).fill(-1);
 let free=u;
 const P=make(u,i=>{
   let j0=i===M?e:z,l=i<m?z*q:j0*q-1;for(let j=0;j<l;j++)privateGroups[i].push(free++);
   return j0*L-(l+1)*H+(i===M?X:0)-(i===Z?X:0);
 });
 ok(free===p&&P.reduce((a,b)=>a+b,0)===U*L-p*H);
 const odd=make(u,i=>(i+Z)%u).filter(i=>P[i]%2),B=Math.floor(odd.length/2),d=P.slice();
 for(let i=0;i<B;i++){
   let x=odd[2*i],y=odd[2*i+1];partner[x]=y;partner[y]=x;d[x]--;d[y]--;
 }
 if(odd.length%2)d[odd.at(-1)]++;
 let zneed=Math.max(0,(d.reduce((x,y)=>x+y,0)-p*T)/2);
 const singles=[],D=d.map((v,i)=>{
   let z=Math.min(zneed,ceil(v,W)); zneed-=z;for(let j=0;j<z;j++)singles.push(i);return v-2*z;
 });
 ok(zneed===0&&singles.length+B<=p);
 const pieces=make(c,()=>[]),tiny=[],big=make(40,()=>[]),other=[];
 const put=(i,used=0)=>{if(D[i]>=T){if(i>m&&i<M)big[used].push(i);else other.push(i);}else if(D[i])tiny.push(i);};
 D.forEach((v,i)=>put(i));let nt=0;
 while(tiny.length){
   const k=big.findIndex(g=>g.length);
   ok(k>=0);
   let x=tiny.pop(),y=k<0?other.pop():big[k].pop(),w=T-D[x];
   pieces[nt++].push([x,D[x]],[y,w]); D[x]=0;D[y]-=w;put(y,k+1);tinySteps++;
 }
 let used=0;
 D.forEach((v,i)=>{
   if(!v)return;
   if(v<T){ok(used===0); pieces[nt++].push([i,v]);return;}
   while(v){let f=Math.min(v,T-used);pieces[nt].push([i,f]);used+=f;v-=f;if(used===T){nt++;used=0;}}
 });
 ok(nt+(used?1:0)<=p);
 const F=make(c,()=>new Set()),unit=Array(c).fill(null),inc=Array(u).fill(0),total=Array(u).fill(0);
 function ordinary(j,i,w){
   F[j].add(i);if(partner[i]>=0)F[j].add(partner[i]);total[i]+=w;inc[i]++;
 }
 for(let j=0;j<p;j++){
   ok(pieces[j].length<=2&&pieces[j].reduce((x,y)=>x+y[1],0)<=T);
   for(let [i,w] of pieces[j]){ok(w>0&&!(w%2));ordinary(j,i,w);}
 }
 const unused=make(p,i=>p-1-i);
 for(let k=0;k<B;k++){
   const x=odd[2*k],y=odd[2*k+1];let pos=unused.length-1;
   while(pos>=0&&(F[unused[pos]].has(x)||F[unused[pos]].has(y)))pos--;
   ok(pos>=0);let j=unused[pos];unused[pos]=unused.at(-1);unused.pop();
   if(e&&(x===Z||y===Z))F[j].add(M);unit[j]=[x,y];for(let i of [x,y]){F[j].add(i);for(let h of privateGroups[i])F[j].add(h);}
 }
 for(let i of singles){let j=unused.pop();unit[j]=[i];ordinary(j,i,2);}
 for(let i=0;i<u;i++)ok(total[i]===d[i]&&inc[i]*W<=12*A0);
 // Complete an allowed permutation by a transposition for each newly processed row.
 let actual=make(c,i=>i);
 for(let j=0;j<c;j++)if(F[j].has(actual[j])){
    let k=(j+1)%c;
    while(k!==j&&(F[j].has(actual[k])||F[k].has(actual[j])))k=(k+1)%c;
    ok(k!==j);[actual[j],actual[k]]=[actual[k],actual[j]];
 }
 ok((new Set(actual)).size===c&&actual.every((h,j)=>!F[j].has(h)));
 ok((2*s+z*q*t+3)*W+12*A0*s<=(L-4*s)*W);
 totalTemplates+=p;totalBridges+=B;
};
cases.forEach(run);
let family=0;
for(let z=2n;z<=120n;z++)for(let v=0n;v<20n;v++){
 const s=50n*z+v,t=s+1n,a=(z+1n)*t,J=t*(a-2n),w=(t-z)*(t-z-1n),R=(J+z-1n)/z-w,L=J+R,b=L+2n-a,c=z*L,r=z*t*b,G=J-z*R;
 ok(a<=b&&b<c&&c<(a-1n)*(b-1n)&&a*b*c===r*(L+c)&&0n<R&&R<J&&12n*z<=G&&G<=(z+1n)*w&&J-R>2n*s*(s-1n));
 family++;
}
console.log(JSON.stringify({cases:cases.length,totalTemplates,totalBridges,tinySteps,remainder,boundary,family}));
