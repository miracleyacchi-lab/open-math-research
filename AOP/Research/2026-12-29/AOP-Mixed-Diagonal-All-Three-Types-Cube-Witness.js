// Concentrated projected core exact finite-field replay.
// No floating arithmetic, no external dependencies; all values from deterministic xorshift32.
// Every tested coefficient is an actual normalized Segre chart monomial or its derivative.
const P=1009;
const mod=x=>((x%P)+P)%P;
let inv=Array(P).fill(0);inv[1]=1;for(let i=2;i<P;i++)inv[i]=mod(-Math.floor(P/i)*inv[P%i]);
function rng(seed){let x=seed>>>0;return ()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return 1+(x>>>0)%(P-1)}}
function rr(rows,n){const a=rows.map(r=>r.map(mod)), piv=[],rowIds=a.map((_,i)=>i);let det=1,r=0;for(let c=0;c<n&&r<a.length;c++){let i=r;while(i<a.length&&a[i][c]===0)i++;if(i===a.length)continue;if(i!==r){[a[i],a[r]]=[a[r],a[i]];[rowIds[i],rowIds[r]]=[rowIds[r],rowIds[i]];det=mod(-det)}let v=a[r][c];det=mod(det*v);for(let j=c;j<n;j++)a[r][j]=mod(a[r][j]*inv[v]);for(let i=0;i<a.length;i++)if(i!==r&&a[i][c]){let k=a[i][c];for(let j=c;j<n;j++)a[i][j]=mod(a[i][j]-k*a[r][j])}piv.push(c);r++}return {a,piv,r,det,rowIds:rowIds.slice(0,r)}}
function nul(rows,n){let R=rr(rows,n),p=new Set(R.piv),free=Array.from({length:n},(_,i)=>i).filter(i=>!p.has(i));let basis=free.map(c=>{let v=Array(n).fill(0);v[c]=1;for(let i=0;i<R.r;i++)v[R.piv[i]]=mod(-R.a[i][c]);return v});return {basis,free,r:R.r}}
function p3(v){let row=[];for(let z=0;z<8;z++){let a=1;for(let i=0;i<3;i++)if(z&(1<<i))a=mod(a*v[i]);row.push(a)}return row}
function dp3(v,j){let row=[];for(let z=0;z<8;z++){if(!(z&(1<<j))){row.push(0);continue}let a=1;for(let i=0;i<3;i++)if(i!==j&&(z&(1<<i)))a=mod(a*v[i]);row.push(a)}return row}
function dot(a,b){return mod(a.reduce((z,x,i)=>mod(z+x*b[i]),0))}
function solve(rows,rhs,n){let R=rr(rows.map((r,i)=>r.concat([rhs[i]])),n+1);if(R.r!==n||R.piv.includes(n))return null;let out=Array(n).fill(0);for(let i=0;i<n;i++)out[R.piv[i]]=R.a[i][n];return out}


function diag(seed){let g=rng(seed),a=g(),b=g();if(a===b||a===mod(-b))return null;
 const s0=[a,a,a],s1=[mod(-a),mod(-a),mod(-a)],h0=[b,b,b],h1=[mod(-b),mod(-b),mod(-b)],m0=[g(),g(),g()],m1=[g(),g(),g()],p=[g(),g(),g()];if(new Set(p).size!==3)return null;
 let C=[h0,h1,m0,m1].map(p3),P0=nul(C,8);if(P0.r!==4)return null;
 let L=[h0,h1,m0,m1].map(z=>nul(C.concat([dp3(z,0),dp3(z,1),dp3(z,2)]),8));if(!L.every(z=>z.basis.length===1)||rr(L.map(z=>z.basis[0]),8).r!==4)return null;
 let log=[];
 for(let ex of [0,1,2]){let N0=nul(C.concat([p3(s0),dp3(s0,ex)]),8),N1=nul(C.concat([p3(s1),dp3(s1,ex)]),8);if(N0.basis.length!==2||N1.basis.length!==2)return null;let NB=N0.basis.concat(N1.basis);if(rr(NB,8).r!==4)return null;
 for(let scalar of [0,1,2]){let M=nul(C.concat([p3(p),...([0,1,2].filter(i=>i!==scalar)).map(i=>dp3(p,i))]),8);if(M.basis.length!==1)return null;
 let der=dot(M.basis[0],dp3(p,scalar));if(!der)return null;
 let co=solve(Array.from({length:4},(_,i)=>NB.map(z=>z[P0.free[i]])),P0.free.map(i=>M.basis[0][i]),4);if(!co)return null;
 let U0=Array.from({length:8},(_,k)=>mod(co[0]*NB[0][k]+co[1]*NB[1][k])),ev=dot(U0,p3(p)),d0=mod(s0[scalar]-p[scalar]),d1=mod(s1[scalar]-p[scalar]);if(!d0||!d1)return null;
 let coeff=mod(ev*(inv[d0]-inv[d1])+der);log.push({ex,scalar,coeff,der,ev,d0,d1,N0:N0.basis,N1:N1.basis,M:M.basis[0],co,U0});}}
 return {seed,a,b,s0,s1,h0,h1,m0,m1,p,coreFree:P0.free,L:L.map(z=>z.basis[0]),log};
}

const literal=diag(1);if(!literal)throw Error('rank failure');const expect=[249,610,118,561,1000,57,190,640,951];if(literal.log.some((z,i)=>z.coeff!==expect[i]))throw Error('coefficient mismatch');console.log(JSON.stringify(literal));
