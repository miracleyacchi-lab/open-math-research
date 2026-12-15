const check=b=>{if(!b)throw Error('failed')};
// Exact cross-products, not floating point.
// (13/16)/(1-1/64)=52/63; (1/12)/(1-1/1024)=256/3069.
// lower=127/128-1/4095.
check((52n*3069n+256n*63n)*128n*4095n < (127n*4095n-128n)*63n*3069n);
check(32n*64n<59n*45n);check(32n*13n<20n*21n);
const pow=(a,k,m)=>{let z=1n;for(let i=0;i<k;i++)z=z*a%m;return z};
let n=0,c=0;
for(let m=10;m<610;m+=4){check((pow(2n,m+3,5n)-7n)%5n===0n);if(m%10===6)check((pow(2n,m+2,11n)-3n)%11n===0n);if(m%10===2)check((m+3)%5===0);if(m%10===4)check((m+1)%5===0);n++}
for(let r=1;r<16;r++){if(r%3===0||r%5===0)continue;for(let u=1;u<16;u+=2){if(pow(BigInt(r),u,3n)===2n&&pow(BigInt(r),u,5n)===4n)check(r===14);c++}}
console.log(`PASS exact inequalities=3, period residues=${n}, exponent residues=${c}`);
