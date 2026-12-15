const text = x => console.log(JSON.stringify(x));
// Supporting arithmetic and exact overlap-quotient replay, NOT a tangent-rank certificate.
const p=1009;
const pow=(a,k)=>{let o=1;for(;k>0;k--)o=o*a%p;return o};
const gcd=(a,b)=>b?gcd(b,a%b):a;
const assert=(b)=>{if(!b)throw Error("assertion failed")};
function rank(M){
 let t=0;
 for(let j=0;j<M[0].length;j++){let q=t;while(q<M.length&&!M[q][j])q++;if(q===M.length)continue;
  [M[q],M[t]]=[M[t],M[q]];let u=pow(M[t][j],p-2);
  for(let k=j;k<M[0].length;k++)M[t][k]=M[t][k]*u%p;
  for(let i=t+1;i<M.length;i++)if(M[i][j]){
   const z=M[i][j];for(let k=j;k<M[0].length;k++)M[i][k]=(M[i][k]+p*p-z*M[t][k])%p;
  }
  if(++t===M.length)break;
 }
 return t;
}
let tests=0,slots=0,caps=0;
for(let d=2;d<=15;d++)for(let s=1;s<d;s++){
 let v=d/gcd(d,s);
 for(let l=1;l<=v;l++){
  let q=Math.floor(l*s/d), n=l*s, M=[];
  for(let k=0;k<n;k++){
   let row=Array(n).fill(0);
   if(k<q*d)for(let j=0;j<q;j++)row[j*d+(k%d)]=pow(1+Math.floor(k/s),j);
   else row[k]=1;
   M.push(row);
  }
  assert(rank(M)===n);tests++;slots+=n;
 }
 for(let h=1;h<=64;h++){
  const m=7,E=m*d+s,q=s/gcd(d,s);
  const cap=Math.floor(h/v)*(v*m+q)+(h%v)*m+Math.floor((h%v)*s/d);
  assert(cap===Math.floor(h*E/d));caps++;
 }
}
function bin(n,k){let r=1n;for(let i=0n;i<k;i++)r=r*(n-i)/(i+1n);return r}
let fam=0;
for(let d=5n;d<=40n;d++){
 let a=d+3n,s=2n,g=d%2n===0n?2n:1n,v=d/g,q=s/g;
 let b=10n*d*(1n+bin(v*s,s));
 const rem=(a+b-2n+d)%d;b+=(s+d-rem)%d;
 const L=a+b-2n,E=L+d,c=(a-1n)*b-(a-2n)-a*d,N=a*b;
 const r=(N*c+L+c-1n)/(L+c),m=(E-s)/d;
 assert(a<=b&&b<c&&c<(a-1n)*(b-1n)&&E===N-r);
 assert(s===E%d&&a>=s+4n&&m-1n+v+q<=b&&r-q>=v*m+bin(v*s,s)-1n);
 assert(E>L&&E<2n*(L-1n));fam++;
}
let base=0;
for(let b=18n;b<=2000n;b+=2n){
 let a=5n,c=4n*b-14n,L=a+b-2n,r=(a*b*c+L+c-1n)/(L+c),E=a*b-r;
 assert(b<c&&c<(a-1n)*(b-1n)&&E===L+2n&&E%2n===1n&&(E-1n)/2n+2n<=b);base++;
}
text({prime:p,block_replays:tests,exact_row_slots:slots,assembly_budget_replays:caps,arbitrary_remainder_families:fam,five_row_arithmetic:base});
