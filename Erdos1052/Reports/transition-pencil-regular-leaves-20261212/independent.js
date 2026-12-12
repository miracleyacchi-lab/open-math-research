// Independent arithmetic regression: direct Gaussian determinants vs permutation polynomial.
const mod=(x,p)=>((x%p)+p)%p;
function pow(x,n,p){let y=1%p;while(n){if(n%2)y=y*x%p;x=x*x%p;n=Math.floor(n/2);}return y;}
function order(x,p){let y=x%p,k=1;while(y!==1){y=y*x%p;k++;}return k;}
function det(A,p){A=A.map(r=>r.slice());let d=1;for(let i=0;i<A.length;i++){let j=i;while(j<A.length&&!A[j][i])j++;if(j===A.length)return 0;if(j!==i){[A[i],A[j]]=[A[j],A[i]];d=mod(-d,p);}let v=A[i][i];d=d*v%p;let z=pow(v,p-2,p);for(j=i+1;j<A.length;j++){let f=A[j][i]*z%p;for(let k=i;k<A.length;k++)A[j][k]=mod(A[j][k]-f*A[i][k],p);}}return d;}
function matrix(d0,d1,B,p){return d0.map((v,i)=>{let r=Array(d0.length).fill(0);r[v]=B;r[d1[i]]=(r[d1[i]]+1)%p;return r;});}
function words(D){let a=[];for(let n=0;n<D**D;n++){let j=n,v=[];for(let i=0;i<D;i++){v.push(j%D);j=Math.floor(j/D);}a.push(v);}return a;}
function state(i,d0,d1){let s=0;for(const x of i.toString(2))s=(x==='0'?d0:d1)[s];return s;}
let counts={polynomials:0,nonsingular:0,nonpermutation:0,determinants:0,returns:0,block_prefixes:0,affine_pumps:0};
for(let D=1;D<=3;D++)for(const d0 of words(D))for(const d1 of words(D)){
  // A polynomial of degree <=D with integer coefficients bounded by 2^D is zero
  // iff it evaluates to zero at all of D+1 distinct points modulo 101.
  let good=false;for(let x=0;x<=D;x++)if(det(matrix(d0,d1,x,101),101))good=true;
  counts.polynomials++;if(!good)continue;counts.nonsingular++;
  if(new Set(d0).size<D||new Set(d1).size<D)counts.nonpermutation++;
  for(const p of [7,23,31,47,59,71])for(let x=1;x<p;x++){let o=order(x,p);if(o%2&&o>D){if(det(matrix(d0,d1,x,p),p)===0)throw Error('singular');counts.determinants++;}}
  if(D>2||d0[0]!==0)continue;
  for(let f=0;f<2**D;f++){
    let init=Array.from({length:D},(_,i)=>(f>>i)&1),B=2,F=init.slice(),seen=new Set();
    while(true){let key=[B,...F].join(',');if(seen.has(key)){if(key!==[2,...init].join(','))throw Error('transient');break;}seen.add(key);F=d0.map((v,i)=>(B*F[v]+F[d1[i]])%7);B=B*B%7;}
    counts.returns++;
    B=2;F=init.slice();for(let k=0;k<5;k++){
      for(let t=1;t<8;t++){let x=0,y=0;for(let i=0;i<t*2**k;i++)x=(2*x+init[state(i,d0,d1)])%7;for(let i=0;i<t;i++)y=(B*y+F[state(i,d0,d1)])%7;if(x!==y)throw Error('prefix');counts.block_prefixes++;}
      F=d0.map((v,i)=>(B*F[v]+F[d1[i]])%7);B=B*B%7;
    }
  }
}
// Direct affine permutations: no need for a common exponent set or primality of labels.
function gcd(x,y){while(y){[x,y]=[y,x%y];}return x;}
for(let M=2;M<=80;M++)for(const b of [2,3,5,7])if(gcd(b,M)===1)for(let ell=1;ell<=4;ell++){
  let A=pow(b,ell,M),o=order(A,M),T=M*o;
  for(const c of [0,1,2,M-1]){let x=1%M;for(let i=0;i<T;i++)x=(A*x+c)%M;if(x!==1%M)throw Error('affine');counts.affine_pumps++;}
}
console.log(JSON.stringify(counts));
