const P=[3n,5n,7n,11n,13n];
function pow(p,e,m){let v=1n;for(;e;e>>=1n,p=p*p%m)if(e&1n)v=v*p%m;return v;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
for(const p of P){let best=null,bc=0n,s=0n,v=p*p-1n;while(!(v&1n)){v>>=1n;s++;}
 for(let c=1n;c<256n;c+=2n)for(let parity=0n;parity<2n;parity++){
  let g=0n,mod=1n<<s;
  if((pow(p,parity,mod)+c)%mod)continue;
  for(let i=0n;i<64n-s;i++){
   mod<<=1n;
   if((pow(p,parity+2n*g,mod)+c)%mod)g+=1n<<i;
   if((pow(p,parity+2n*g,mod)+c)%mod)throw Error('lift');
  }
  const e=parity+2n*g;if(best===null||e<best){best=e;bc=c;}
 }
 if(best<=1000000000008n)throw Error('bridge');console.log(String(p),String(best),String(bc));
}
let count=0;
for(let m=6n;m<64n;m++)for(let j=1n;j<=8n;j++)for(const p of P){
 let T=1n<<(m+j),z=p;while(z*p<T)z*=p;
 if(T-z<(1n<<j))throw Error('small bridge');count++;
}
console.log('small bridge cases',count);
for(const [z,a,b] of [[511n,7n,73n],[262141n,11n,23831n],[524283n,3n,174761n],[262081n,137n,1913n]])if(z!==a*b||gcd(a,b)!==1n)throw Error('factor');
if(32!==31+1||62!==2*31||122!==2*61||242!==2*121||241*17!==4097)throw Error('m4');
console.log('small certificates 4; m=4 example PASS');
let n=0,eligible=0,mx=0;
const primes=P.map(Number),gcdN=(a,b)=>b?gcdN(b,a%b):a;
const residues=primes.map(p=>{let a=[1];for(let i=1;i<=60068;i++)a.push(2*a[i-1]%p);return a;});
for(let m=0;m<60060;m++){
 if(m%4||m%3!==1||![0,2,3].includes(m%5))continue;n++;
 function weights(start){
  if(gcdN(m+start,15015)!==1)return [];
  let r=primes.map((p,i)=>(residues[i][m+start]+p-1)%p),ans=[];
  if(r.includes(0))return ans;
  // Enumerate each subset of later offsets, requiring odd successive gaps.
  for(let mask=0;mask<(1<<(8-start));mask++){
   let z=start,w=1<<(8-start),u=r.slice(),ok=true;
   for(let j=start+1;j<=8;j++)if(mask&(1<<(j-start-1))){let h=j-z;if(!(h%2)){ok=false;break;}
    u=u.map((x,i)=>((1<<h)*x-1+primes[i])%primes[i]);if(u.includes(0)){ok=false;break;}z=j;w+=1<<(8-j);
   }if(ok)ans.push(w);
  }return ans;
 }
 let a=weights(1);if(!a.length)continue;eligible++;
 let bits=0n;for(const w of a)bits|=1n<<BigInt(w);
 const mask=(1n<<256n)-1n;
 for(const z of [3,5,7]){let old=bits;for(const w of weights(z))bits|=old<<BigInt(w);bits&=mask;}
 for(let w=255;w>mx;w--)if(bits&(1n<<BigInt(w))){mx=w;break;}
}
if(n!==3003||eligible!==2160||mx!==250)throw Error('screen');console.log('scale eight',n,eligible,mx);
