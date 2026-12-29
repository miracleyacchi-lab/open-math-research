
const p=1009,m=x=>((x%p)+p)%p;
const dot=(u,v)=>m(u.reduce((s,x,i)=>s+x*v[i],0)), e=(n,i)=>Array.from({length:n},(_,j)=>+(i===j));
function inv(x){let z=1,n=p-2;for(;n;n>>=1){if(n&1)z=m(z*x);x=m(x*x);}return z}
function rr(A,n){A=A.map(r=>r.map(m));let P=[],i=0;for(let j=0;j<n&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[i],A[k]]=[A[k],A[i]];let z=inv(A[i][j]);for(let l=j;l<n;l++)A[i][l]=m(A[i][l]*z);for(let k=0;k<A.length;k++)if(k!==i&&A[k][j]){let v=A[k][j];for(let l=j;l<n;l++)A[k][l]=m(A[k][l]-v*A[i][l]);}P.push(j);i++;}return [A,P]}
function nulls(A,n){let [M,P]=rr(A,n);return Array.from({length:n},(_,i)=>i).filter(i=>!P.includes(i)).map(i=>{let z=e(n,i);P.forEach((j,h)=>z[j]=m(-M[h][i]));return z})}
const rank=(A,n)=>rr(A,n)[1].length, kron=(u,v)=>u.flatMap(x=>v.map(y=>m(x*y)));

const ts=[[1,2,3,4,5,6],[1,2,4,8,16,32],[2,3,5,7,11,13],[1,4,5,6,11,19],[1,3,4,7,12,13]];
const G=ts.map(t=>{
 const k0=[t[2]-t[1],-(t[2]-t[0]),t[1]-t[0]];
 const k1=[t[5]-t[4],-(t[5]-t[3]),t[4]-t[3]];
 return k0.flatMap((x,i)=>k1.map((y,j)=>m(x*y*(t[3+j]-t[i]))));
});
const M=G.slice(0,3), ps=rr(M,9)[1], R=M.map(z=>ps.map(i=>z[i])); const [[a,b,c],[d,ee,f],[g,h,i]]=R; const det=m(a*(ee*i-f*h)-b*(d*i-f*g)+c*(d*h-ee*g)); if(ps.length!==3||det===0)throw Error('gradient rank witness'); console.log(JSON.stringify({ts:ts.slice(0,3),pivotColumns:ps,selected:R,det_mod1009:det}));