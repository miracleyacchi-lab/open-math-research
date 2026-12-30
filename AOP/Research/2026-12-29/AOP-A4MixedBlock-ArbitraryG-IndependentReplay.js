const out=(() => {
const P=1009;let state=0;
function reset(seed){state=seed;}
function rnd(){state=(Math.imul(1664525,state)+1013904223)>>>0;return 1+state%(P-1);}
function vec(n){return [1,...Array.from({length:n-1},rnd)];}
function e(n,i){return Array.from({length:n},(_,j)=>+(i===j));}
function tensor(a,b,c){const out=new Int32Array(a.length*b.length*c.length);let k=0;for(const x of a)for(const y of b)for(const z of c)out[k++]=x*y*z%P;return out;}
function pow(a,n){let r=1;while(n){if(n&1)r=r*a%P;a=a*a%P;n>>=1;}return r;}
function rank(cols,N){let R=0;for(let j=0;j<N&&R<cols.length;j++){let q=R;while(q<cols.length&&!cols[q][j])q++;if(q===cols.length)continue;[cols[R],cols[q]]=[cols[q],cols[R]];const v=cols[R],inv=pow(v[j],P-2);for(let t=j;t<N;t++)v[t]=v[t]*inv%P;for(let i=R+1;i<cols.length;i++){const w=cols[i],f=w[j];if(f)for(let t=j;t<N;t++)w[t]=(w[t]+P*P-f*v[t])%P;}R++;}return R;}
function run(A,B,C,g,hA,hB,hC,seed){reset(seed);const cols=[];for(let k=0;k<g;k++){const a=vec(A),b=vec(B),c=vec(C);cols.push(tensor(a,b,c));for(let i=1;i<A;i++)cols.push(tensor(e(A,i),b,c));for(let i=1;i<B;i++)cols.push(tensor(a,e(B,i),c));for(let i=1;i<C;i++)cols.push(tensor(a,b,e(C,i)));}for(let k=0;k<hA;k++){const b=vec(B),c=vec(C);for(let i=0;i<A;i++)cols.push(tensor(e(A,i),b,c));}for(let k=0;k<hB;k++){const a=vec(A),c=vec(C);for(let i=0;i<B;i++)cols.push(tensor(a,e(B,i),c));}for(let k=0;k<hC;k++){const a=vec(A),b=vec(B);for(let i=0;i<C;i++)cols.push(tensor(a,b,e(C,i)));}return [cols.length,rank(cols,A*B*C)];}
function cases(){let seed=112233;const C=[[3,3,3,3,2,0,0,seed++],[3,3,3,0,3,3,3,seed++]];for(const t of [12,13,14])for(let u=-4;u<=4;u++){const g=t+u,h=Math.floor((3*t*t-g*(2*t+1))/3);C.push([3,t,t,g,h,0,0,seed++]);C.push([3,t,3,0,t-u,3,t+u,seed===112278?991123:seed]);seed++;}return C;}
let seed=4012026;const C=[];function check(A,B,C0,g,hA,hB,hC){C.push([A,B,C0,g,hA,hB,hC,seed++]);}check(4,4,4,4,6,0,0);check(4,4,4,0,8,4,4);check(4,4,4,0,12,4,0);for(const g of [4,5,6,7])for(let u=0;u<4;u++)for(let v=0;v<4;v++){const b=g+u,c=g+v;check(4,b,c,g,Math.floor((4*b*c-g*(b+c+2))/4),0,0);}for(const g of [4,5,6,7])for(let u=0;u<4;u++){const b=g+u;check(4,b,4,0,3*b-g,4,g);check(4,b,4,0,4*b-g,0,g);}return C.map(c=>({case:c,result:run(...c)}));
})();
console.log(JSON.stringify(out,null,2));
if(out.length!==99||out.some(x=>x.result[0]!==x.result[1]))throw Error('rank failure');
