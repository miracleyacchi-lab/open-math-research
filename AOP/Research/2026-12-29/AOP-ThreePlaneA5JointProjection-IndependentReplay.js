const out=(() => {
const P=1009, n=15, d=5;
const mod=x=>((x%P)+P)%P;
function pow(a,n){let r=1;while(n){if(n&1)r=mod(r*a);a=mod(a*a);n>>=1;}return r;}
function normals(a,b){let i=-1,j=-1,det=0;outer:for(let x=0;x<d;x++)for(let y=x+1;y<d;y++){const z=mod(a[x]*b[y]-a[y]*b[x]);if(z){i=x;j=y;det=z;break outer;}}if(i<0)throw Error("Pair rank");const inv=pow(det,P-2),out=[];for(let k=0;k<d;k++){if(k===i||k===j)continue;const v=new Int32Array(d);v[k]=1;v[i]=mod((-a[k]*b[j]+a[j]*b[k])*inv);v[j]=mod((-a[i]*b[k]+a[k]*b[i])*inv);out.push(v);}return out;}
function rank(A){let r=0;for(let j=0;j<A[0].length&&r<A.length;j++){let k=r;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[k],A[r]]=[A[r],A[k]];let v=A[r],inv=pow(v[j],P-2);for(let i=r+1;i<A.length;i++){let w=A[i],f=mod(w[j]*inv);if(f)for(let t=j;t<w.length;t++)w[t]=(w[t]+P*P-f*v[t])%P;}r++;}return r;}
function run(diag,seed){let state=seed;function rnd(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state%1008+1;}function av(){return Array.from({length:n},(_,i)=>{const a=rnd(),b=rnd();return i<5?[a,b,0,0,0]:i<10?[0,0,a,b,0]:[b,0,b,0,a];});}
const X=av(),Y=diag?X:av();let rows=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(!diag||i!==j)for(const v of normals(X[i],Y[j]))rows.push([i,j,v]);const R=rows.length,H=R/d,F=Array.from({length:H},()=>[Array.from({length:n},rnd),Array.from({length:n},rnd)]);const A=rows.map(([i,j,v])=>{const row=new Int32Array(R);for(let h=0;h<H;h++){const a=mod(F[h][0][i]*F[h][1][j]);for(let k=0;k<d;k++)row[h*d+k]=mod(a*v[k]);}return row;});return {diag,seed,R,H,rank:rank(A)};}
return [run(true,20261235),run(false,20261236)];
})();
console.log(JSON.stringify(out,null,2));if(out.some(x=>x.rank!==x.R))throw Error('rank mismatch');
