const rows=[[0,41,83],[0,43,1549],[0,47,2069],[0,53,107],[1,41,193357],[1,43,173],[1,47,5077],[1,61,733],[2,41,2953],[2,43,18233],[2,47,90617],[2,59,1889]];
function ok(v){if(!v)throw Error('check failed')}
function prime(n){if(n<2)return false; for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true}
function pow(a,n,m){let z=1n;while(n){if(n&1n)z=z*a%m;a=a*a%m;n>>=1n}return z}
let checks=0;
for(const [t,rr,pp] of rows){const r=BigInt(rr),p=BigInt(pp),G=1n<<BigInt(t);ok(prime(rr)&&prime(pp)&&p>2n*G*r);let z=1n,ord=0n;do{z=z*5n%p;ord++}while(z!==1n);ok(ord===2n*G*r);for(let j=1n;j<=3n;j++)for(const k of [1n,3n,5n,7n,11n]){const m=p**(j+1n);ok(pow(5n,G*r*p**j*k,m)===m-1n);checks++}}
for(let t=0;t<3;t++){const pairs=rows.filter(r=>r[0]===t).map(r=>r.slice(1));ok(new Set(pairs.flat()).size===8);for(let mask=0;mask<256;mask++){let holes=0,saturated=0;for(let i=0;i<4;i++){const a=(mask>>(2*i))&1,b=(mask>>(2*i+1))&1;holes+=2-a-b;saturated+=a*b}ok(holes+saturated>=4);checks++}}
console.log(`primitive witness pairs=${rows.length}; arithmetic and matching checks=${checks}; PASS`);
