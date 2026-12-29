// Concentrated projected core exact finite-field replay.
// No floating arithmetic, no external dependencies; all values from deterministic xorshift32.
// Every tested coefficient is an actual normalized Segre chart monomial or its derivative.
const P=1009;
const mod=x=>((x%P)+P)%P;
let inv=Array(P).fill(0);inv[1]=1;for(let i=2;i<P;i++)inv[i]=mod(-Math.floor(P/i)*inv[P%i]);
function rng(seed){let x=seed>>>0;return ()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return 1+(x>>>0)%(P-1)}}
function rr(rows,n){const a=rows.map(r=>r.map(mod)), piv=[],rowIds=a.map((_,i)=>i);let det=1,r=0;for(let c=0;c<n&&r<a.length;c++){let i=r;while(i<a.length&&a[i][c]===0)i++;if(i===a.length)continue;if(i!==r){[a[i],a[r]]=[a[r],a[i]];[rowIds[i],rowIds[r]]=[rowIds[r],rowIds[i]];det=mod(-det)}let v=a[r][c];det=mod(det*v);for(let j=c;j<n;j++)a[r][j]=mod(a[r][j]*inv[v]);for(let i=0;i<a.length;i++)if(i!==r&&a[i][c]){let k=a[i][c];for(let j=c;j<n;j++)a[i][j]=mod(a[i][j]-k*a[r][j])}piv.push(c);r++}return {a,piv,r,det,rowIds:rowIds.slice(0,r)}}
function nul(rows,n){let R=rr(rows,n),p=new Set(R.piv),free=Array.from({length:n},(_,i)=>i).filter(i=>!p.has(i));let basis=free.map(c=>{let v=Array(n).fill(0);v[c]=1;for(let i=0;i<R.r;i++)v[R.piv[i]]=mod(-R.a[i][c]);return v});return {basis,free,r:R.r}}
function coords(h,t){
 const x=h+1+t,b=x-1,c=x, rows=[];
 for(let a=0;a<h+1;a++)for(let j=0;j<4;j++){let v=[];if(a>0)v.push(a-1);if(j&1)v.push(b);if(j&2)v.push(c);rows.push(v)}
 for(let a=h+1;a<x;a++){rows.push([a-1],[a-1,b,c])}
 return {rows,S:x+1,q:2*h+2+t,b0:rows.length};
}
const mon=(v,I)=>I.reduce((z,i)=>mod(z*v[i]),1);
function test(h,t,seed){let next=rng(seed),{rows,S,q,b0}=coords(h,t),vs=Array.from({length:q},()=>Array.from({length:S},next));
 let pm=vs.map(v=>rows.map(I=>mon(v,I))),M=nul(pm,b0);if(M.r!==q)throw Error('mark rank');
 let normals=vs.map((v,i)=>{let ds=Array.from({length:S},(_,j)=>rows.map(I=>I.includes(j)?mon(v,I.filter(k=>k!==j)):0)),N=nul(pm.concat(ds),b0);if(N.basis.length!==h)throw Error('normal h');return N.basis.map(w=>M.free.map(c=>w[c]))});
 let log=[];
 for(let e=1;e<=h;e++){
  for(let K of new Set([Math.floor(e*q/h),Math.ceil(e*q/h)])){
   let beta=Array.from({length:K},()=>Array.from({length:e},next));
   let A=[];for(let i=0;i<K;i++)for(let L of normals[i])A.push(beta[i].flatMap(b=>L.map(l=>mod(b*l))));
   let R=rr(A,e*q),want=Math.min(h*K,e*q);log.push({e,K,rank:R.r,want,pivotProduct:R.det});
   if(R.r!==want)return {h,t,seed,ok:false,log};
  }
 }
 return {h,t,seed,ok:true,log};
}
function run(h0,h1){let out=[];for(let h=h0;h<=h1;h++)for(let t=0;t<h;t++){let ok=false;for(let trial=0;trial<3&&!ok;trial++){let seed=0x6af4f00d+h*10007+t*503+trial*65537;let z=test(h,t,seed);out.push(z);ok=z.ok}if(!ok)break}return out}
function p3(v){let row=[];for(let z=0;z<8;z++){let a=1;for(let i=0;i<3;i++)if(z&(1<<i))a=mod(a*v[i]);row.push(a)}return row}
function dp3(v,j){let row=[];for(let z=0;z<8;z++){if(!(z&(1<<j))){row.push(0);continue}let a=1;for(let i=0;i<3;i++)if(i!==j&&(z&(1<<i)))a=mod(a*v[i]);row.push(a)}return row}
function dot(a,b){return mod(a.reduce((z,x,i)=>mod(z+x*b[i]),0))}
function solve(rows,rhs,n){let R=rr(rows.map((r,i)=>r.concat([rhs[i]])),n+1);if(R.r!==n||R.piv.includes(n))return null;let out=Array(n).fill(0);for(let i=0;i<n;i++)out[R.piv[i]]=R.a[i][n];return out}
function mixedCubeWitness(seed,exclude=2){let next=rng(seed);
 // source projections (0,0),(1,1); common P=[[2,1],[1,1]];
 // alternate projected ordinary core pair via arbitrary distinct U endpoints, solve V endpoints from P decomposition.
 let s0=[0,0,0],s1=[1,1,1],U=[next(),next()];if(U[0]===U[1])return null;
 // solve rows of [ [1,1], [u0,u1] ] inverse times P, normalize second-factor row to first entry1.
 let den=mod(U[1]-U[0]),a0=mod((2*U[1]-1)*inv[den]),b0=mod((U[1]-1)*inv[den]),a1=mod((-2*U[0]+1)*inv[den]),b1=mod((-U[0]+1)*inv[den]);if(!a0||!a1)return null;
 let h0=[U[0],mod(b0*inv[a0]),mod(b0*inv[a0])],h1=[U[1],mod(b1*inv[a1]),mod(b1*inv[a1])];
 let m0=[next(),next(),next()],m1=[next(),next(),next()],j=[0,next(),0];j[2]=j[1];
 let C=[h0,h1,m0,m1].map(p3),P0=nul(C,8);if(P0.r!==4)return null;
 let N0=nul(C.concat([p3(s0),dp3(s0,exclude)]),8),N1=nul(C.concat([p3(s1),dp3(s1,exclude)]),8),M=nul(C.concat([p3(j),dp3(j,1),dp3(j,2)]),8);if(N0.basis.length!==2||N1.basis.length!==2||M.basis.length!==1)return null;
 if(!dot(M.basis[0],dp3(j,0)))return null;
 let NB=N0.basis.concat(N1.basis);let coeff=solve(Array.from({length:4},(_,i)=>NB.map(x=>x[P0.free[i]])),P0.free.map(c=>M.basis[0][c]),4);if(!coeff)return null;
 let U0=Array(8).fill(0).map((_,k)=>mod(coeff[0]*NB[0][k]+coeff[1]*NB[1][k]));let eval0=dot(U0,p3(j));if(!eval0)return null;
 let L=[h0,h1,m0,m1].map(v=>nul(C.concat([dp3(v,0),dp3(v,1),dp3(v,2)]),8));if(!L.every(x=>x.basis.length===1)||rr(L.map(x=>x.basis[0]),8).r!==4)return null;
 return {seed,exclude,h0,h1,m0,m1,j,N0:N0.basis,N1:N1.basis,M:M.basis[0],coeff,U0,eval0,der:dot(M.basis[0],dp3(j,0))};
}

// Recreate independent witness in the exact rational crossing model.
// Core second coordinates (913/1827,225/451) reduce to (888,439).
const witU=[1,2].map(ex=>mixedCubeWitness(1,ex));
if(witU.some(z=>!z)||witU[0].eval0!==10||witU[1].eval0!==811||witU.some(z=>z.der!==53))throw Error('shared-scalar cube witness');
const s0=[0,0,0],s1=[1,1,1],h0=[226,mod(913*inv[1827%P]),mod(913*inv[1827%P])],h1=[914,mod(225*inv[451]),mod(225*inv[451])],m0=[70,432,18],m1=[881,155,835];
function p2(v){return [1,v[0],v[1],mod(v[0]*v[1])]}
const cross=[s0,s1,h0,h1].map(p2);if(rr(cross,4).r!==3||rr(cross.slice(0,2),4).r!==2||rr(cross.slice(2),4).r!==2)throw Error('cross incidence');
let P2=[2,1,1,1];if(rr(cross.concat([P2]),4).r!==3||rr(cross.slice(2).concat([P2]),4).r!==2||mod(P2[0]*P2[3]-P2[1]*P2[2])===0)throw Error('off-Q common point');
// Under factor bases given by source U endpoints (0,1) and core V endpoints h0[1],h1[1],
// compute ratios of core first factors and source second factors.
function ratio(x,a,b){return mod((x-a)*inv[mod(b-x)])}
let ra=ratio(h0[0],0,1),rb=ratio(h1[0],0,1),rc=ratio(s0[1],h0[1],h1[1]),rd=ratio(s1[1],h0[1],h1[1]);
if([ra,rb,rc,rd].some(x=>!x)||mod(ra*rd)!==mod(rb*rc)||ra===rb)throw Error('special ruled quadric model');
function testIdentified(ex){let j=[438,0,0];let C=[h0,h1,m0,m1].map(p3),P0=nul(C,8);
 let N0=nul(C.concat([p3(s0),dp3(s0,ex)]),8),N1=nul(C.concat([p3(s1),dp3(s1,ex)]),8),M=nul(C.concat([p3(j),dp3(j,0),dp3(j,2)]),8);
 if(P0.r!==4||N0.basis.length!==2||N1.basis.length!==2||M.basis.length!==1)throw Error('identified normal rank');
 let NB=N0.basis.concat(N1.basis),co=solve(Array.from({length:4},(_,i)=>NB.map(x=>x[P0.free[i]])),P0.free.map(k=>M.basis[0][k]),4);if(!co)throw Error('identified complementary normals');
 let U0=Array(8).fill(0).map((_,k)=>mod(co[0]*NB[0][k]+co[1]*NB[1][k]));
 let L=[h0,h1,m0,m1].map(v=>nul(C.concat([dp3(v,0),dp3(v,1),dp3(v,2)]),8));
 if(!L.every(x=>x.basis.length===1)||rr(L.map(x=>x.basis[0]),8).r!==4)throw Error('core normal ranks');
 return {exclude:ex,eval0:dot(U0,p3(j)),der:dot(M.basis[0],dp3(j,1)),N0:N0.basis,N1:N1.basis,M:M.basis[0],co,U0};}
let witV=[1,2].map(testIdentified);if(witV[0].eval0!==386||witV[1].eval0!==912||witV.some(z=>z.der!==495))throw Error('identified-scalar cube witness');
let replay={P,ratios:[ra,rb,rc,rd],shared: witU,identified:witV};console.log(JSON.stringify(replay));
