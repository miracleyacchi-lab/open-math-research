// Exact weighted moment subset; synthetic exponent profiles only.
let count=0;function test(ks){let A=ks.reduce((a,k)=>a*(k+2),1),s=0,m=ks.map(()=>0);
function rec(i,w,js){if(i===ks.length){s+=w;js.forEach((j,l)=>m[l]+=w*j);return}for(let j=0;j<=ks[i];j++)rec(i+1,w*(j?1:2),[...js,j])}
rec(0,1,[]);if(s!==A||ks.some((k,i)=>2*(k+2)*m[i]!==A*k*(k+1)||3*m[i]<A*k))throw Error("moment");count++}
function go(ks){test(ks);if(ks.length<4)for(let k=1;k<=4;k++)go([...ks,k])}go([]);console.log(count);
