function mod(x){x%=1009;return x<0?x+1009:x}
function inv(x){x=mod(x);if(!x)throw Error("zero");let a=1,e=1007;while(e){if(e&1)a=mod(a*x);x=mod(x*x);e>>=1}return a}
function rk(rows){let M=rows.map(r=>r.map(mod));let nr=M.length,nc=M[0].length,r=0,piv=[];for(let c=0;c<nc&&r<nr;c++){let j=r;while(j<nr&&!M[j][c])j++;if(j===nr)continue;[M[r],M[j]]=[M[j],M[r]];let u=inv(M[r][c]);for(let k=c;k<nc;k++)M[r][k]=mod(M[r][k]*u);for(let h=r+1;h<nr;h++){let v=M[h][c];if(v)for(let k=c;k<nc;k++)M[h][k]=mod(M[h][k]-v*M[r][k])}piv.push(c);r++}return {rank:r,piv}}
function evaluate(P){let {a,b,lam,mu,t,wb,wc,fix,marks}=P, i0=0;for(let j=1;j<a;j++){if(!mod(lam[j]-lam[0])||!mod(mu[j]-mu[0]))throw Error("bad slopes")}
let LB=Array(a).fill(0),LC=Array(a).fill(0);for(let j=1;j<a;j++){LB[j]=mod(t[j-1]*inv(lam[j]-lam[0]));LC[j]=mod(t[j-1]*inv(mu[j]-mu[0]));LB[0]=mod(LB[0]-LB[j]);LC[0]=mod(LC[0]-LC[j]);}
wb=wb.map(r=>r.slice());wc=wc.map(r=>r.slice());for(let q=0;q<b;q++){let x=0,y=0;for(let j=0;j<a;j++)if(j!==fix){x=mod(x+LB[j]*wb[j][q]);y=mod(y+LC[j]*wc[j][q])}wb[fix][q]=mod(-x*inv(LB[fix]));wc[fix][q]=mod(-y*inv(LC[fix]));}
let rows=Array.from({length:2*a*b},()=>[]);let add=(v)=>{v.forEach((x,i)=>rows[i].push(mod(x)))}, zero=()=>Array(2*a*b).fill(0);for(let i=0;i<a;i++){let js=[...Array(a).keys()].filter(j=>j!==i), j0=js[js.length-1];for(let j of js.slice(0,-1)){let v=zero();for(let q=0;q<b;q++){v[i*b+q]=mod((wb[j][q]-wb[i][q])*inv(lam[j]-lam[i])-(wb[j0][q]-wb[i][q])*inv(lam[j0]-lam[i]));v[a*b+i*b+q]=mod((wc[j][q]-wc[i][q])*inv(mu[j]-mu[i])-(wc[j0][q]-wc[i][q])*inv(mu[j0]-mu[i]));}add(v)}}
let lr=rk(rows);for(let {x,y,z} of marks){for(let side=0;side<2;side++)for(let power=0;power<2;power++){let v=zero(),f=side?z:y,e=side?lam:mu;for(let i=0;i<a;i++)for(let q=0;q<b;q++)v[side*a*b+i*b+q]=mod(x[i]*f[q]*(power?e[i]:1));add(v)}}let rr=rk(rows);return {leakage:lr.rank,rank:rr.rank,piv:rr.piv,shape:[rows.length,rows[0].length],zeroB:wb[fix],zeroC:wc[fix]}}

// Usage: provide literal parameters P from immutable raw JSON, call evaluate(P).
// Checks actual shared global-zero tilts, row leakage and all actual receiver arm images modulo 1009.
