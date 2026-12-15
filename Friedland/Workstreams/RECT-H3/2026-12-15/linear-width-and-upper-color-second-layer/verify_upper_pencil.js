// Actual radial and pure-arm matrix replay for arbitrary q.
function assert(x,msg='assert'){if(!x)throw new Error(msg)}
function isp(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true}
function pow(x,k,p){let y=1;for(;k;k=Math.floor(k/2),x=(x*x)%p)if(k%2)y=(x*y)%p;return y}
function setup(t){let p=2003;while(!isp(p)||(p-1)%t)p++;let g=2;for(;g<p;g++)if(Array.from({length:t},(_,i)=>pow(g,(p-1)/t*i,p)).filter((x,i,a)=>a.indexOf(x)===i).length===t)break;return [p,pow(g,(p-1)/t,p)]}
function norm(x,p){return ((x%p)+p)%p}
function rank(cols,p){if(!cols.length)return 0;let A=cols.map(x=>Int32Array.from(x)),h=A.length,w=A[0].length,j=0;for(let c=0;c<w;c++){let i=j;while(i<h&&!A[i][c])i++;if(i===h)continue;[A[i],A[j]]=[A[j],A[i]];let u=pow(A[j][c],p-2,p);for(let k=c;k<w;k++)A[j][k]=A[j][k]*u%p;for(i=j+1;i<h;i++)if(A[i][c]){let z=A[i][c];for(let k=c;k<w;k++)A[i][k]=norm(A[i][k]-z*A[j][k],p)}j++;if(j===h)return j}return j}
function coeffNor(a,b,q,k,e,D){
  let t=k*e+q,[p,th1]=setup(t),r=(a-k-1)*b+D;
  assert(1<=k&&1<=e&&0<=q&&q<=e&&a>=k*(q+2)+3&&t<=Math.min(b,r)&&0<=D&&e*D<=(e-q)*b);
  let w=k*(q+2)+2, theta=[], xs=[], zs=[];
  for(let i=0;i<t;i++){let x=pow(th1,i,p);theta.push(x);let a1=[];
    for(let j=0;j<k;j++)for(let l=0;l<q+2;l++)a1.push(pow(x,j*e+l,p));
    a1.push(pow(x,k*e,p),pow(x,k*e+1,p));while(a1.length<a)a1.push(0);xs.push(a1);
    zs.push(Array.from({length:e},(_,l)=>pow(x,l,p)));
  }
  function kernel(M){
    let A=M.map(x=>x.slice()),piv=[],j=0;
    for(let c=0;c<a;c++){
      let i=j;while(i<A.length&&!A[i][c])i++;if(i===A.length)continue;
      [A[j],A[i]]=[A[i],A[j]];
      let v=pow(A[j][c],p-2,p);for(let l=c;l<a;l++)A[j][l]=A[j][l]*v%p;
      for(i=0;i<A.length;i++)if(i!==j&&A[i][c]){
        v=A[i][c];for(let l=c;l<a;l++)A[i][l]=norm(A[i][l]-v*A[j][l],p);
      }
      piv.push(c);j++;if(j===A.length)break;
    }
    assert(piv.length===k+1);
    let out=[];for(let c=0;c<a;c++)if(!piv.includes(c)){
      let z=Array(a).fill(0);z[c]=1;
      piv.forEach((x,j)=>z[x]=norm(-A[j][c],p));out.push(z);
    }return out;
  }
  let Mrad=[];
  let yunit=(j)=>Array.from({length:b},(_,i)=>+(i===j));
  let dot=(v,h)=>norm(v.reduce((s,x,i)=>s+x*h[i],0),p);
  for(let j=0;j<b;j++){
    let om=Array.from({length:q},(_,i)=>(j*q+i)%e), P=[1];
    for(let i of om){let a=theta[i],Q=Array(P.length+1).fill(0);
      P.forEach((v,j)=>{Q[j]=norm(Q[j]-a*v,p);Q[j+1]=norm(Q[j+1]+v,p)});P=Q;
    }
    let Q=P, selected=j<t;
    if(selected){Q=Array(P.length+1).fill(0);P.forEach((v,l)=>{Q[l]=norm(Q[l]-theta[j]*v,p);Q[l+1]=norm(Q[l+1]+v,p)})}
    let f=Array.from({length:k+1},()=>Array(a).fill(0));
    for(let i=0;i<k;i++)Q.forEach((v,l)=>f[i][i*(q+2)+l]=v);
    if(selected){f[k][w-2]=norm(-theta[j],p);f[k][w-1]=1}else f[k][w-2]=1;
    f[k][w]=1;
    let bas=kernel(f);
    if(selected){
      assert(f.every(v=>!dot(v,xs[j])),'own radial not killed');
      let out=[xs[j]];for(let x of bas)if(rank([...out,x],p)>out.length)out.push(x);
      assert(out.length===a-k-1);bas=out;
    }
    bas.forEach(x=>Mrad.push([x,yunit(j)]));
  }
  let wv=Array(a).fill(0);wv[w]=1;
  for(let l=0;l<D;l++)Mrad.push([wv,Array.from({length:b},(_,j)=>pow(j+1,l,p))]);
  assert(Mrad.length===r);
  function col(x,y,z){let out=new Int32Array(a*b*e);for(let i=0;i<a;i++)if(x[i])for(let j=0;j<b;j++)if(y[j])for(let u=0;u<e;u++)out[(i*b+j)*e+u]=x[i]*y[j]*z[u]%p;return out}
  let C=[],units=Array.from({length:e},(_,i)=>Array.from({length:e},(_,j)=>+(i===j)));
  for(let [x,y] of Mrad)for(let z of units)C.push(col(x,y,z));
  for(let i=0;i<t;i++)for(let j=0;j<b;j++)if(i!==j)C.push(col(xs[i],yunit(j),zs[i]));
  let d=rank(C,p);assert(d===C.length,'literal failure '+[a,b,k,q,e,D,d,C.length]);
  return `${[a,b,k,q,e,D]} prime=${p} rank=${d}/${C.length}`;
}
for(let [k,q,e] of [[1,0,2],[1,1,2],[2,0,2],[2,0,3],[2,1,2],[2,1,3],[2,2,3],[2,3,4],[2,2,2],[3,1,2],[3,2,3],[4,2,3]]){
  let a=k*(q+2)+3,b=k*e+q+2,D=Math.floor((e-q)*b/e);
  console.log(coeffNor(a,b,q,k,e,D))
}
