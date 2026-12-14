const C={packets:0,units:0,forced_rows:0,terminal:0,cosets:0,deep:0,examples:0};
const v=(x,p)=>{let s=0;while(x%p===0n){x/=p;s++}return s};
const ok=x=>{if(!x)throw Error('failed')};
function mu(n){let z=1;for(let p=2;p<=n;p++){if(n%p)continue;n/=p;z=-z;if(n%p===0)return 0}return z}
function radical(n){let r=1;for(let p=2;p<=n;p++){if(n%p)continue;r*=p;while(n%p===0)n/=p}return r}
for(const beta of [5,13,17,29])for(const b of [1,2,4,8]){
 const B=BigInt(beta);
 for(let d=3;d<=91;d+=2){let num=1n,den=1n;for(let f=1;f<=d;f+=2)if(d%f===0){let a=B**BigInt(b*f)+1n,z=mu(d/f);if(z===1)num*=a;if(z===-1)den*=a}ok(num%den===0n);let Q=num/den;ok(Q>1n&&Q%4n===1n&&v(Q-1n,B)===b*d/radical(d));C.packets++}
 for(const q of [3,5,7,11,13,17,19,23,29,31,37,41,43,47])for(let j=1;j<=3;j++){if(q**j>3000)continue;const x=B**BigInt(b*q**(j-1));let Q=1n;for(let i=1;i<q;i++)Q=1n-x*Q;const t=v(BigInt(q-1),2n),r=v(B**BigInt(b)-1n,2n),s=v(Q-1n,2n);ok(s===r+t-1);ok(((Q-1n)>>BigInt(s))%4n===((((B**BigInt(b)-1n)>>BigInt(r))*BigInt(q)**BigInt(j-1)*(BigInt(q-1)>>BigInt(t)))%4n));C.units++}
}
for(let Q=21n;Q<24001n;Q+=20n){let s=v(Q-1n,2n),p=Q,T=(Q-1n)>>BigInt(s);for(let i=0;i<s;i++){ok(p%5n===1n&&p%2n===1n);if(Q%3n===1n)ok(p%3n===1n);if(i<s-1){ok((p+1n)%4n===2n);p=(p+1n)/2n}else ok(v(p+1n,2n)===1+v(T+1n,2n));C.forced_rows++}if(Q%3n===1n&&T%4n===1n)ok(((p+1n)/4n)%3n===2n)}
for(let h=3;h<=200;h++)for(let s=2;s<=10;s++){let p=(1n<<BigInt(h))-1n;for(let i=0;i<s-1;i++)p=2n*p-1n;let m=v(p-1n,5n);if(m)ok(BigInt(h-1)%(4n*5n**BigInt(m-1))===0n);C.terminal++}
for(const r of [3,7,13,17,19,31,79,157,313]){let H=new Set([1]);for(let t=2%r;t!==1;t=t*2%r)H.add(t);for(let z=0;z<r;z++){let t=z,hit=false;for(let j=0;j<H.size;j++){if(t===(r-1))hit=true;t=t*2%r}ok(hit===H.has((r-z)%r));C.cosets++}}
for(const b of [1,2,4,8])for(const q of [3,5,7,11,13,17,19,23,29,31,37,41,43])for(let j=2;j<=4;j++){let m=BigInt(b*q**(j-1));ok(m>=BigInt(q)&&m>=3n&&5n**(m-1n)>=m*m&&m*m>=BigInt(b*q**j));C.deep++}
for(const [q,a] of [[43,1],[67,1],[103,3],[229,1]]){let Q=(5n**BigInt(q)+1n)/6n,s=v(Q-1n,2n);ok(((Q-1n)>>BigInt(s))%4n===BigInt(a));C.examples++}
console.log(JSON.stringify(Object.fromEntries(Object.entries(C).sort())))
