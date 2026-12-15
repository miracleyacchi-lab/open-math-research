// Actual radial and pure-arm matrix replay for arbitrary q.
function assert(x,msg='assert'){if(!x)throw new Error(msg)}
function isp(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true}
function pow(x,k,p){let y=1;for(;k;k=Math.floor(k/2),x=(x*x)%p)if(k%2)y=(x*y)%p;return y}
function setup(t){let p=2003;while(!isp(p)||(p-1)%t)p++;let g=2;for(;g<p;g++)if(Array.from({length:t},(_,i)=>pow(g,(p-1)/t*i,p)).filter((x,i,a)=>a.indexOf(x)===i).length===t)break;return [p,pow(g,(p-1)/t,p)]}
function norm(x,p){return ((x%p)+p)%p}
function rank(cols,p){if(!cols.length)return 0;let A=cols.map(x=>Int32Array.from(x)),h=A.length,w=A[0].length,j=0;for(let c=0;c<w;c++){let i=j;while(i<h&&!A[i][c])i++;if(i===h)continue;[A[i],A[j]]=[A[j],A[i]];let u=pow(A[j][c],p-2,p);for(let k=c;k<w;k++)A[j][k]=A[j][k]*u%p;for(i=j+1;i<h;i++)if(A[i][c]){let z=A[i][c];for(let k=c;k<w;k++)A[i][k]=norm(A[i][k]-z*A[j][k],p)}j++;if(j===h)return j}return j}
function one(a,b,q,e,D){
 let t=2*e-q,[p,theta]=setup(t),E=2*b-D,r=a*b-E;
 assert(a>=q+5&&e>=q&&t<=Math.min(b,r)&&e*D<=q*b);
 let xs=[],zs=[],th=[];for(let i=0;i<t;i++){let u=pow(theta,i,p);th.push(u);xs.push([1,u,...Array.from({length:q+2},(_,j)=>pow(u,e-q+j,p)),...Array(a-q-4).fill(0)]);zs.push(Array.from({length:e},(_,j)=>pow(u,j,p)))}
 let rad=[],units=Array.from({length:e},(_,i)=>Array.from({length:e},(_,j)=>+(i===j)));
 function col(x,y,z){let A=new Int32Array(a*b*e);for(let i=0;i<a;i++)if(x[i])for(let j=0;j<b;j++)if(y[j])for(let k=0;k<e;k++)A[(i*b+j)*e+k]=x[i]*y[j]*z[k]%p;return A}
 let yunit=(j)=>Array.from({length:b},(_,k)=>+(k===j));
 for(let j=0;j<b;j++){
   let l=Array.from({length:q},(_,k)=>(q*j+k)%e+1),p0=[1];
   for(let u of l){let v=Array(p0.length+1).fill(0),rec=pow(u,p-2,p);p0.forEach((x,k)=>{v[k]=norm(v[k]+x,p);v[k+1]=norm(v[k+1]-rec*x,p)});p0=v}
   let coeff=Array.from({length:q},(_,k)=>p0[q-k]);
   let f=Array(a).fill(0),f2=Array(a).fill(0),j0=j<t?th[j]:null,w=q+4;
   if(j0===null){f[0]=1;f2[2+q]=1;coeff.forEach((v,k)=>f2[2+k]=v)}
   else{f[0]=norm(-j0,p);f[1]=1;f2[2+q+1]=1;f2[2+q]=norm(-j0,p);coeff.forEach((v,k)=>{f2[3+k]=norm(f2[3+k]+v,p);f2[2+k]=norm(f2[2+k]-v*j0,p)});}
   f2[w]=1;
   let piv=0;if(!f[0])piv=1;let basis=[];
   for(let i=0;i<a;i++)if(i!==piv&&i!==w){let x=Array(a).fill(0);x[i]=1;x[piv]=norm(-f[i]*pow(f[piv],p-2,p),p);x[w]=norm(-f2[i]-x[piv]*f2[piv],p);basis.push(x)}
   if(j<t){let prev=[xs[j]],dot=(x,y)=>norm(x.reduce((z,k,i)=>z+k*y[i],0),p);assert(!dot(f,xs[j])&&!dot(f2,xs[j]));
      for(let x of basis)if(rank([...prev,x],p)>prev.length)prev.push(x);assert(prev.length===a-2);basis=prev}
   for(let x of basis)rad.push([x,yunit(j)]);
 }
 let w=Array(a).fill(0);w[q+4]=1;
 for(let l=0;l<D;l++)rad.push([w,Array.from({length:b},(_,j)=>pow(j+1,l,p))]);
 assert(rad.length===r)
 let C=[];for(let [x,y] of rad)for(let z of units)C.push(col(x,y,z));
 for(let i=0;i<t;i++)for(let j=0;j<b;j++)if(i!==j)C.push(col(xs[i],yunit(j),zs[i]));
 let got=rank(C,p);assert(got===C.length,"literal mismatch "+[a,b,q,e,D,got,C.length]);return [[a,b,q,e,D],p,got]
}
for(let q=1;q<=4;q++)for(let e=q;e<=q+2;e++){let b=2*e-q+2;let D=Math.floor(q*b/e);console.log(JSON.stringify(one(q+5,b,q,e,D)))}
