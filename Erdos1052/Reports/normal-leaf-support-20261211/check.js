function check(){
function omega(n){let c=0;for(let d=2;d*d<=n;d++)if(n%d===0){c++;while(n%d===0)n/=d}return c+(n>1?1:0)}
let counts=[0,0,0,0];
const ok=b=>{if(!b)throw Error("arithmetic failure")};
for(let s=3n;s<100n;s++)for(let m=2n;m<15n;m++){let r=m*s-1n;ok((s+1n)*(r+1n)*(s-1n)<=(s+1n)*s*(r-1n));ok((r-1n+2n*s)*(s-1n)<=2n*s*(r-1n));counts[0]++}
for(let p=3;p<2000;p+=2){let n=p+1;while(n%2===0)n/=2;let d=omega(n),k=omega((p+1)/2);ok(d<=k&&k<=d+1);counts[1]++}
for(let q=3n;q<40n;q++)for(let d=1n;d<=8n;d++){let v=q**d;ok(2n*v-2n>=v);counts[2]++}
for(let q=3n;q<100n;q+=2n)for(let k=1n;k<40n;k++){ok(2n*q*k-2n>=q*k);counts[3]++}
return counts;
}
console.log(JSON.stringify(check()));
