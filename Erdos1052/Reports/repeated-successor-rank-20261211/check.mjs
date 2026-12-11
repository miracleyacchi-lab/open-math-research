console.log((function replay(){
const assert=(x)=>{if(!x)throw Error("check")};
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const factor=(n)=>{let p=2n,fs=new Map();while(p*p<=n){while(n%p===0n){fs.set(p,(fs.get(p)||0)+1);n/=p}p++}if(n>1n)fs.set(n,1);return fs};
function rank(A){A=A.map(r=>r.map(BigInt));let k=0;for(let j=0;A.length&&j<A[0].length&&k<A.length;j++){let i=k;while(i<A.length&&A[i][j]===0n)i++;if(i===A.length)continue;[A[k],A[i]]=[A[i],A[k]];for(let t=k+1;t<A.length;t++){const a=A[t][j],b=A[k][j];if(!a)continue;A[t]=A[t].map((x,s)=>b*x-a*A[k][s]);let g=A[t].reduce(gcd,0n);if(g)A[t]=A[t].map(x=>x/g)}k++}return k}
let norm=0,boundary=0,known=0;
for(const l of [2n,3n,5n,7n])for(let y=1n;y<=12n;y++){let d=1n,v=1n;for(const [p,e] of factor(y**l+1n)){d*=p**(BigInt(e)%l);v*=p**(BigInt(e)/l)}assert(d>1n&&d*v**l-y**l===1n);let a=Array(Number(l)).fill(0n);for(let i=0n;i<l;i++){let c=y**(l-1n-i)*v**i;a[Number(i)]+=y*c;if(i+1n===l)a[0]-=v*c*d;else a[Number(i+1n)]-=v*c}assert(a[0]===-1n&&a.slice(1).every(x=>!x));norm++}
let s=1052;const rnd=(n)=>{s=(s*48271)%2147483647;return s%n};const diff=(A,m)=>A.map(r=>r.slice(1,m).map(x=>x-r[0]));
for(let z=0;z<240;z++){const m=1+rnd(7),t=1+rnd(6),d=1+rnd(6);const A=Array.from({length:d},()=>Array.from({length:m+t},()=>rnd(8)));for(let j=0;j<t;j++)A.push([...Array(m).fill(0),...Array.from({length:t},(_,k)=>+(k===j))]);assert(rank(diff(A,m+t))>=rank(diff(A,m))+t);boundary++}
for(const vals of [[2,3],[3,4,5],[2,5,9],[3,5,7,13,64],[3,7,11,13,19,37,79,109,157,313,625,262144]]){let xs=vals.map(BigInt),fs=xs.map(x=>factor(x+1n)),ps=xs.map(x=>[...factor(x).keys()][0]);assert(xs.reduce((a,x)=>a*(x+1n),1n)===2n*xs.reduce((a,x)=>a*x,1n));let A=ps.map(p=>fs.map(f=>f.get(p)||0));for(let m=1;m<=xs.length;m++){let B=new Set();for(const p of xs.slice(0,m)){if(p===2n||factor(p).get(p)!==1)continue;for(let j=m;j<xs.length;j++)if(fs[j].has(p))B.add(j)}assert(rank(diff(A,xs.length))>=rank(diff(A,m))+B.size);known++}}
return {norm,boundary,known}
})());
