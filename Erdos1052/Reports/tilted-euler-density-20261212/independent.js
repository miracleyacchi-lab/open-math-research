const assert=require('node:assert/strict');
let C={digits:0,expansion:0,multisets:0,taylor:0,tilt_algebra:0};
for(let b=2n;b<=5n;b++){let den=b**5n; for(let m=0;m<=4;m++) {function walk(i,s){if(i===m){assert((den-s%den)*b**BigInt(m)>=den);C.digits++;return;}for(let j=0n;j<=6n;j++)walk(i+1,s+b**j);}walk(0,0n);}}
for(const hs of [[1,3,4],[2,5,7],[3,4,9],[4,6,11]]){for(let U=1;U<=30;U++){let n=0;for(let i=0;i*hs[0]<=U;i++)for(let j=0;i*hs[0]+j*hs[1]<=U;j++)n+=1+Math.floor((U-i*hs[0]-j*hs[1])/hs[2]);let dp=Array(U+1).fill(0);dp[0]=1;for(let h of hs)for(let j=h;j<=U;j++)dp[j]+=dp[j-h];assert.equal(n,dp.reduce((a,b)=>a+b));C.multisets++;}for(let b=2n;b<=5n;b++)for(let n=1;n<hs.length;n++){let P=1n,D=1n,R=1n,E=1n;hs.forEach((h,i)=>{let x=b**BigInt(h);if(i<n){P*=x-1n;D*=x;}else{R*=x-1n;E*=x;}});let A=P*R,B=D*E;assert.equal((B*P-A*D)*R,A*D*(E-R));assert(B*P>A*D);C.expansion++;}}
for(let k=28n;k<1000n;k++){assert(k**4n>=384n*k*(k+1n));C.taylor++;}
for(let k=1n;k<200n;k++)for(let i=1n;i<10n;i++){let z=k*i;assert(4n*(k+1n)*z*144n<=1152n*z*z);C.tilt_algebra++;}
console.log(JSON.stringify(C));
