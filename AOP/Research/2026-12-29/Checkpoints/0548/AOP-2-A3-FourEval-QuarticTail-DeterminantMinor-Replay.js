// Exact finite coefficient minor witness; not a scan of tensor formats.
const p=1009;
const q=[[365,689,18,272,1],[411,688,983,318,1],[14,148,239,393,1],[117,872,108,177,1],[28,583,734,474,1],[500,772,636,593,1],[747,476,802,933,1]];
const intervals=[[1,1],[1,2],[1,3],[1,4],[1,5],[1,6],[1,7],[2,2],[2,3],[2,4],[2,5],[2,6],[2,7],[3,3],[3,4],[3,5],[3,6],[3,7],[4,4],[4,5],[4,6],[4,7],[5,5],[5,6],[5,7]];
const mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return c;};
const A=intervals.map(([i,j])=>{let a=[1];for(let k=1;k<=7;k++)if(k<i||k>j)a=mul(a,q[k-1]);while(a.length<25)a.push(0);return a;});
const inv=a=>{for(let x=1;x<p;x++)if(a*x%p===1)return x;throw Error("zero pivot")};
let det=1;
for(let j=0;j<25;j++){let i=A.findIndex((row,k)=>k>=j&&row[j]!==0);if(i<0)throw Error("singular");if(i!==j){[A[i],A[j]]=[A[j],A[i]];det=(p-det)%p;}const z=A[j][j];det=det*z%p;const iz=inv(z);for(let k=j+1;k<25;k++){const f=A[k][j]*iz%p;for(let l=j;l<25;l++)A[k][l]=(A[k][l]-f*A[j][l]%p+p)%p;}}
if(det!==463)throw Error("unexpected determinant "+det);
console.log(JSON.stringify({prime:p,rows:25,columns:25,determinant:det}));