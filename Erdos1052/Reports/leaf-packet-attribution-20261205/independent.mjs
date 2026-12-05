import assert from 'node:assert/strict';
const P=(b,n)=>BigInt(b)**BigInt(n), counts={path_steps:0,witness_thresholds:0,base_grid:0,base_admissible_relaxed:0,layer_residue_sequences:0};
for(let p=3n;p<100n;p+=2n)for(let m=2n;m<20n;m+=2n){const r=m*p-1n;assert((p+1n)*(r+1n)*(p-1n)<=(p+1n)*p*(r-1n));counts.path_steps++}
for(let k=1;k<=60;k++)for(const b of [2,5]){const J=b===2?3*k+1:k+1,D=4n*P(b,2*J), Bp=16n*BigInt(k+2)*P(b,2*J);let z=1n;while(z<=Bp)z*=2n;assert(z>Bp&&4n*Bp<4n*z);const sn=BigInt(2*k+4);assert(2n*D*sn===Bp);assert(D*sn<Bp-sn);counts.witness_thresholds++}
for(let K=1;K<=16;K++){let J=3*K+1,D=4n*P(2,2*J);for(let k=4;k<=10;k++){let b=2**k;if(b<Math.max(16,3*K+1))continue;let B=P(2,b);for(let W=0;W<=K;W++)for(let z=-1;z<=3*K+2;z++){let tn=P(5,W)*P(2,Math.max(0,-z)),td=P(2,Math.max(0,z));let n=tn*B,d=td*(B+1n);counts.base_grid++;if(n>d&&157n*n<313n*d){assert(W>0&&z>=0&&z<=3*K);assert(D*(n-d)>=d);counts.base_admissible_relaxed++}}}}
const qs=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73];
for(let k=3;k<=60;k++)for(const q of qs){let m=P(2,k)%30n, prev=true;for(let j=0;j<10;j++){const now=m%3n===2n||m%5n===4n||m%10n===6n;assert(j?prev||now:now);prev=now;m=m*BigInt(q)%30n}counts.layer_residue_sequences++}
console.log(JSON.stringify(counts));
