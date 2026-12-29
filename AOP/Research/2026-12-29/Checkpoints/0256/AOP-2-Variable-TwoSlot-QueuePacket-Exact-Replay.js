// node replay.js raw.json; finite exact quotient regression only
const fs=require('fs'),D0=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
for(const raw of D0){const {P,n,h,s,m,T,D,z}=raw,N=n+h;const mod=x=>(x%P+P)%P;function pow(a,b){let r=1;while(b){if(b&1)r=r*a%P;a=a*a%P;b>>=1}return r}
 const I=Array(P).fill(0);I[1]=1;for(let i=2;i<P;i++)I[i]=P-Math.floor(P/i)*I[P%i]%P;
 let cols=[];
 // m independent localized P_i=t^h-z_i fibers
 for(let i=0;i<m;i++)for(let l=0;l<n;l++){let c=Array(m*N).fill(0);c[i*N+l]=mod(-z[i]);c[i*N+l+h]=1;cols.push(c)}
 // s actual same extra-axis quotient maps E0+E1D, B weights z_i^T_j
 for(let j=0;j<s;j++)for(let l=0;l<n;l++){let c=[];for(let i=0;i<m;i++){let v=Array(N).fill(0),w=pow(z[i],T[j]);v[l]=w;for(let k=0;k<n;k++)if(D[k][l])v[k+h]=mod(v[k+h]+w*D[k][l]);c.push(...v)}cols.push(c)}
 let A=Array.from({length:m*N},(_,i)=>cols.map(c=>c[i])),r=0,piv=[];
 for(let j=0;j<cols.length&&r<A.length;j++){let p=r;while(p<A.length&&!A[p][j])p++;if(p===A.length)continue;[A[p],A[r]]=[A[r],A[p]];let inv=I[A[r][j]];for(let k=r+1;k<A.length;k++)if(A[k][j]){let q=A[k][j]*inv%P;for(let l=j;l<cols.length;l++)A[k][l]=mod(A[k][l]-q*A[r][l]);}piv.push(j);r++}
 if(r!==raw.rank||r!==Math.min(A.length,cols.length)||JSON.stringify(piv)!==JSON.stringify(raw.pivots))throw Error('mismatch '+[n,h,s,m]);
 console.log([n,h,s,m].join('/')+' '+A.length+'x'+cols.length+' rank '+r+' exact PASS');
}