// Regenerate exact compact templates without NumPy, from the original Python seeds.
function buildTemplates(){
  const P=101,mod=x=>((x%P)+P)%P, inv=Array(P).fill(0);
  for(let i=1;i<P;i++)for(let j=1;j<P;j++)if(i*j%P===1){inv[i]=j;break}
  const rng=seed=>{
    let a=new Uint32Array(624),idx=624;a[0]=19650218;
    for(let i=1;i<624;i++)a[i]=(Math.imul(1812433253,a[i-1]^(a[i-1]>>>30))+i)>>>0;
    let i=1;
    for(let k=624;k>0;k--){a[i]=((a[i]^Math.imul(a[i-1]^(a[i-1]>>>30),1664525))+(seed>>>0))>>>0;if(++i>=624){a[0]=a[623];i=1}}
    for(let k=623;k>0;k--){a[i]=((a[i]^Math.imul(a[i-1]^(a[i-1]>>>30),1566083941))-i)>>>0;if(++i>=624){a[0]=a[623];i=1}}
    a[0]=0x80000000;
    return ()=>{let v;do{if(idx===624){for(let k=0;k<624;k++){let y=(a[k]&0x80000000)|(a[(k+1)%624]&0x7fffffff);a[k]=(a[(k+397)%624]^(y>>>1)^((y&1)?0x9908b0df:0))>>>0}idx=0}let y=a[idx++];y^=y>>>11;y^=(y<<7)&0x9d2c5680;y^=(y<<15)&0xefc60000;y^=y>>>18;v=y>>>25}while(v>=P);return v};
  };
  const ctrl=rng(20261208);
  if(Array.from({length:12},ctrl).join(",")!=="65,21,86,4,68,86,46,40,15,78,57,29")throw Error("Python RNG control failed");
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let z=a%b;a=b;b=z}return a};
  const frac=(a,b=1n)=>{if(!b)throw Error("zero fraction denominator");if(!a)return [0n,1n];if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]};
  const sub=(x,y)=>frac(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
  const mul=(x,y)=>frac(x[0]*y[0],x[1]*y[1]);
  const div=(x,y)=>frac(x[0]*y[1],x[1]*y[0]);
  function depBasis(cols,piv){
    let F=Array.from({length:12},(_,i)=>[...piv.map(k=>frac(BigInt(cols[k][i]))),...cols.map(v=>frac(BigInt(v[i])))]);
    for(let i=0;i<12;i++){
      let k=i;while(k<12&&!F[k][i][0])k++;if(k===12)throw Error("singular integer pivot");
      [F[i],F[k]]=[F[k],F[i]];const q=F[i][i];
      for(let j=i;j<33;j++)F[i][j]=div(F[i][j],q);
      for(k=0;k<12;k++){if(k===i)continue;const a=F[k][i];if(a[0])for(let j=i;j<33;j++)F[k][j]=sub(F[k][j],mul(a,F[i][j]));}
    }
    const out=[];
    for(let k=0;k<21;k++)if(!piv.includes(k)){
      let den=1n;for(let i=0;i<12;i++){let d=F[i][12+k][1];den=den/gcd(den,d)*d}
      let w=Array(21).fill(0n);w[k]=den;
      for(let i=0;i<12;i++){let [num,dd]=F[i][12+k];w[piv[i]]-=num*(den/dd)}
      let g=0n;for(const x of w)g=gcd(g,x);w=w.map(x=>x/g);
      if(w[k]%101n===0n)throw Error("dependency scale not a unit modulo 101");
      for(let i=0;i<12;i++){let q=0n;for(let l=0;l<21;l++)q+=BigInt(cols[l][i])*w[l];if(q)throw Error("bad exact local dependency")}
      out.push(w);
    }
    return out;
  }
  function basis(n){
    const piv=Array(n),selected=[];
    return {selected,put(col,tag){
      let v=col.map(mod);
      for(let i=0;i<n;i++)if(v[i]){
        if(!piv[i]){let z=inv[v[i]];for(let j=i;j<n;j++)v[j]=v[j]*z%P;piv[i]=v;selected.push({tag,col});return true}
        let x=v[i];for(let j=i;j<n;j++)v[j]=(v[j]-x*piv[i][j]+P*P)%P;
      }return false;
    }}
  }
  function traceOf(cols){
    const n=cols.length;
    let M=Array.from({length:n},(_,i)=>cols.map(c=>mod(c[i]))),trace=[];
    for(let k=0;k<n;k++){
      let q=k;while(q<n&&!M[q][k])q++;if(q===n)throw Error("selected minor singular");
      trace.push(q);[M[k],M[q]]=[M[q],M[k]];
      let a=M[k][k];
      for(let i=k+1;i<n;i++){let x=M[i][k];if(!x)continue;for(let j=k;j<n;j++)M[i][j]=(a*M[i][j]-x*M[k][j]+P*P)%P}
    }
    for(let i=0;i<n;i++){if(!M[i][i])throw Error("zero diagonal");for(let j=0;j<i;j++)if(M[i][j])throw Error("not triangular")}
    return trace;
  }
  function run(h,j,e,cross,seed){
    const t0=h===6?8:h,v0=3*h-2*t0,core=3*h*h-t0*(2*h+1);
    const b=h+2*j,c=b+e,r=t0+3*j,N=3*b*c,arms=3+b+c,baseN=r*arms;
    const D0=core+2*v0*j+e*(3*h-t0+3*j);
    const f=cross?3*h*h:0,fillRank=cross?core:0;
    const D=D0-3*j-fillRank,p=Math.ceil(D/3),K=baseN+f+3*p;
    if(D<0)return null;
    const ran=rng(seed),vec=n=>Array.from({length:n},ran),unit=(n,i)=>Array.from({length:n},(_,k)=>+(k===i));
    const pad=(v,n,start)=>Array.from({length:n},(_,k)=>v[k-start]??0),zero=n=>Array(n).fill(0);
    const pts=[];
    for(let k=0;k<t0;k++){
      if(h===6)pts.push([vec(3),pad(vec(h),b,0),pad(vec(h),c,0),zero(b),zero(c)]);
      else pts.push([vec(3),unit(b,k),unit(c,k),zero(b),zero(c)]);
    }
    for(let s=0;s<j;s++)for(let k=0;k<3;k++){let off=h+2*s;pts.push([vec(3),pad(vec(2),b,off),pad(vec(2),c,off),pad(vec(h),b,0),pad(vec(h),c,0)])}
    const prod=(x,y,z)=>x.flatMap(a=>y.flatMap(q=>z.map(k=>a*q*k))),add=(a,b)=>a.map((x,i)=>x+b[i]);
    const base=[],diff=[];
    for(const [x,y,z,dy,dz] of pts){
      for(let i=0;i<3;i++){let u=unit(3,i);base.push(prod(u,y,z));diff.push(add(prod(u,dy,z),prod(u,y,dz)))}
      for(let i=0;i<b;i++){let u=unit(b,i);base.push(prod(x,u,z));diff.push(prod(x,u,dz))}
      for(let i=0;i<c;i++){let u=unit(c,i);base.push(prod(x,y,u));diff.push(prod(x,dy,u))}
    }
    const B=basis(N);
    for(let k=0;k<baseN;k++)B.put(base[k],k);
    const baseRank=B.selected.length;if(baseRank!==N-D0)return null;
    let deps=[];
    for(let s=0;s<j;s++){
      let lc=[],row=[],off=h+2*s;
      for(let i=0;i<3;i++)for(let y=0;y<2;y++)for(let z=0;z<2;z++)row.push(i*b*c+(off+y)*c+off+z);
      for(let l=0;l<3;l++){let pt=(t0+3*s+l)*arms;lc.push(pt,pt+1,pt+2,pt+3+off,pt+3+off+1,pt+3+b+off,pt+3+b+off+1)}
      let local=lc.map(k=>row.map(q=>base[k][q])),pivB=basis(12);
      local.forEach((v,k)=>pivB.put(v,k));if(pivB.selected.length!==12)return null;
      let exact=depBasis(local,pivB.selected.map(x=>x.tag)),before=B.selected.length,nsel=0;
      for(const w of exact){
        let dd=Array(N).fill(0);
        for(let q=0;q<N;q++){let a=0n,d=0n;for(let k=0;k<21;k++){a+=BigInt(base[lc[k]][q])*w[k];d+=BigInt(diff[lc[k]][q])*w[k]}if(a)throw Error("dependency failed on full ambient tensor");dd[q]=Number((d%101n+101n)%101n)}
        if(B.put(dd,K+3*s+nsel)){deps.push(...w.map(x=>x.toString()));nsel++}
      }if(nsel!==3||B.selected.length!==before+3)return null;
    }
    if(cross){let before=B.selected.length;for(let i=0;i<3;i++)for(let y=0;y<h;y++)for(let z=0;z<h;z++)B.put(unit(N,i*b*c+y*c+z),baseN+i*h*h+y*h+z);if(B.selected.length!==before+fillRank)return null}
    const py=[],pz=[];
    for(let s=0;s<p;s++){let y=vec(b),z=vec(c);py.push(...y);pz.push(...z);for(let i=0;i<3;i++)B.put(prod(unit(3,i),y,z),baseN+f+3*s+i);if(B.selected.length!==Math.min(N,N-D+3*(s+1)))return null}
    if(B.selected.length!==N)return null;
    const sel=B.selected.map(x=>x.tag);if(new Set(sel).size!==N)throw Error("duplicate selected column");
    for(let k=0;k<N;k++){let u=sel[k];let stage=u<baseN?0:u>=K?1+Math.floor((u-K)/3):u<baseN+f?j+1:j+2+Math.floor((u-baseN-f)/3);let expected=k<baseRank?0:k<baseRank+3*j?1+Math.floor((k-baseRank)/3):k<baseRank+3*j+fillRank?j+1:j+2+Math.floor((k-baseRank-3*j-fillRank)/3);if(stage!==expected)throw Error("prefix index mismatch")}
    return {h,j,e,cross,t0,b,c,r,N,f,p,K,baseRank,fillRank,seed,x:pts.flatMap(q=>q[0]),y:pts.flatMap(q=>q[1]),z:pts.flatMap(q=>q[2]),dy:pts.flatMap(q=>q[3]),dz:pts.flatMap(q=>q[4]),py,pz,dep:deps,sel,trace:traceOf(B.selected.map(q=>q.col))};
  }
  const cases=[];for(const h of [3,4,5,6])for(let j=0;j<3;j++)for(let e=0;e<3;e++)cases.push([h,j,e,false]);for(const h of [3,4,5,6])cases.push([h,3,0,true]);
  return cases.map((v,i)=>{for(let k=0;k<30;k++){const q=run(...v,20261208+1000*i+k);if(q)return {...q,index:i,retry:k}}throw Error("archived seed schedule failed for "+JSON.stringify(v))});
}
function source(v){
  const i=v.index,args=[v.h,v.t0,v.j,v.e,v.f,v.p].join(" "),N=v.N,total=v.K+3*v.j;
  return `
/-! Original jet(${v.h},${v.j},${v.e},${v.cross?"cross":"joint"}), GF(101),
seed ${v.seed}, original retry ${v.retry}. The dep coefficients are
exact integer dependences of the literal 21 local columns. -/
namespace Tile${i}
private def d : Data ${args} := {
${["x","y","z","dy","dz","py","pz","dep"].map(k=>"  "+k+" := "+arr(v[k])).join("\n")} }
private def cols : Array (Fin ${total}) := ${arr(v.sel)}
private def sel (i : Fin ${N}) : Aug ${args} :=
  (augCode ${args}).symm (cols[i.val]?.getD 0)
private def swaps : Array (Fin ${N}) := ${arr(v.trace)}
private def trace : List (Fin ${N} × Fin ${N}) :=
  (List.finRange ${N}).map (fun i => (i,swaps[i.val]?.getD i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem supports : Respects d := by
  unfold Respects markAllowed
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem stages : StagesOK sel ${v.baseRank} ${v.fillRank} := by
  unfold StagesOK
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem depZero : ∀ q u,shortProd (A d) d q u=0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rankCheck :
    CompactModularElimination.check (CompactModularElimination.ofMatrix (minor d sel)) trace=true := by
  decide +kernel

theorem verified : ∃ d : Data ${args}, ∃ sel : Fin ${N} → Aug ${args},
    Verified d sel ${v.baseRank} ${v.fillRank} :=
  ⟨d,sel,checked d sel ${v.baseRank} ${v.fillRank} trace supports stages depZero rankCheck⟩

#print axioms verified
end Tile${i}
`;
}
const arr = a => '#['+a.join(',')+']';
for (const v of buildTemplates()) console.log(source(v));
