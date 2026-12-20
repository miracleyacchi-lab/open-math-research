// Independent BigInt check, synthetic arithmetic only.
let count=0;
for(let d0=1n;d0<=4n;d0++)for(let d1=1n;d1<=4n;d1++)for(let d2=1n;d2<=4n;d2++)for(const l of [10n,25n])for(const t of [4n,10n,20n])for(let k=1n;k<=8n;k++)for(const A of [1n,3n]){
 const M=t*d1,m0=t*d2,K=M**k;
 let X=l*d0-d1; X=m0*X-A;
 for(let j=1n;j<k;j++)X=M*X-A;
 const n=(X+1n)/d2+1n, ds=n*d2-X;
 const val=d1*(d2*M*n-d2*n+d2*M*K+(A-d2)*K-ds*M+ds-A)-d0*d2*M*K*l+d0*d2*K*l;
 if(val!==0n)throw Error('identity');count++;
}
let squares=0;
for(let x=3n;x<10n;x++)for(let y=3n;y<10n;y++)for(const z of [1n,11n,17n])for(const m of [2n,4n,10n])for(const n of [2n,4n,10n]){
 const N=(x+1n)*(y+1n)*(z===1n?1n:z+1n),P=x*y*z,D=4n*P-N;
 const X=m*x-1n,Y=n*y-1n;
 const da=4n*X*y*z-m*N,db=4n*x*Y*z-n*N,dab=4n*X*Y*z-m*n*N;
 if(dab!==n*da+m*db-m*n*D+4n*z)throw Error('square');squares++;
}
console.log(count,squares);
