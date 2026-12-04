const audit = function audit() {
  let seed=20261204;
  function rand(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%m}
  const max=(a,b)=>a>b?a:b, abs=a=>a<0n?-a:a;
  const pow=(a,n)=>a**BigInt(n);
  const mod=(a,m)=>(a%m+m)%m;
  const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
  function trim(a){while(a.length>1&&a.at(-1)===0n)a.pop();return a}
  function add(a,b){let c=Array(max(a.length,b.length)).fill(0n);for(let i=0;i<c.length;i++)c[i]=(a[i]??0n)+(b[i]??0n);return trim(c)}
  function scale(a,b){return trim(a.map(x=>x*b))}
  function mul(a,b){let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)}
  function shift(a,j){return Array(j).fill(0n).concat(a)}
  function evalp(a,z){let s=0n;for(let i=a.length-1;i>=0;i--)s=s*z+a[i];return s}
  const norm=a=>a.reduce((s,x)=>s+abs(x),0n);
  function ck(x,msg="certificate assertion failed"){if(!x)throw Error(msg)}
  function row(beta,g,b,d,kids,mark=false){let p=pow(beta,b)*pow(g,d)*kids.reduce((s,x)=>s*x.p,1n)-1n;return {kind:0,b,d,kids,mark,p}}
  function block(beta,g,word,l,child){let M=1n,U=0n,s=0,t=0,p=child.p;for(let [b,d] of word){let m=pow(beta,b)*pow(g,d);M*=m;U=m*U+1n;s+=b;t+=d}for(let z=0;z<l;z++)for(let [b,d] of word)p=pow(beta,b)*pow(g,d)*p-1n;ck(p*(M-1n)===pow(M,l)*((M-1n)*child.p-U)+U);return {kind:1,M,U,s,t,l,b:s*l,d:t*l,kids:[child],mark:true,p}}
  const report={synthetic_trees:0, polynomial_nodes:0, negative_offsets:0, mod_constant_checks:0, exact_resultants:0, independent_modular_rank:0, actual_prime_source_controls:0, actual_linear_resultant_controls:0, positive_coeff_no_positive_root:0, approximate_profiles:0, local_approximations:0, aggregate_degree_checks:0, aggregate_budget_checks:0};
  function poly(v,beta,g,ell,u,kap){
    let children=v.kids.map(x=>poly(x,beta,g,ell,u,kap));
    let Ds=children.reduce((s,x)=>s*x.D,1n), Ps=children.reduce((s,x)=>mul(s,x.P),[1n]);
    let L=children.reduce((s,x)=>s+x.L,0), degree=children.reduce((s,x)=>s+x.degree,0);
    let j=v.mark?Math.floor((v.b+Math.floor(u/2))/u):0, delta=v.b-j*u;
    if(delta<0)report.negative_offsets++;
    let dp=max(0,delta),dm=max(0,-delta),D,P;
    if(v.kind===0){
      if(v.mark)ck(mod(pow(g,v.d)*v.kids.reduce((s,x)=>s*x.p,1n),ell)===0n,"row mark");
      D=pow(beta,dm)*Ds;
      P=add(shift(scale(Ps,pow(beta,dp)*pow(g,v.d)),j),[-D]);
      L+=1+Math.abs(delta)+kap*v.d;
    }else{
      ck(mod(v.M-1n,ell)!==0n&&mod((v.M-1n)*v.kids[0].p-v.U,ell)===0n,"block mark");
      D=pow(beta,dm)*(v.M-1n)*Ds;
      P=add(shift(scale(add(scale(Ps,v.M-1n),[-v.U*Ds]),pow(beta,dp)*pow(g,v.d)),j),[pow(beta,dm)*v.U*Ds]);
      L+=v.s+kap*v.t+2+kap*v.d+Math.abs(delta);
    }
    degree+=j;
    ck(v.p>1n&&D>0n&&D<=pow(beta,L)&&norm(P)<=pow(beta,L),"norm");
    ck(evalp(P,pow(beta,u))===D*v.p,"evaluation");
    ck(P.length-1===degree&&P.at(-1)>0n,"degree");
    ck(gcd(D,ell)===1n&&mod(P[0]-D*v.p,ell)===0n&&P.slice(1).every(x=>mod(x,ell)===0n),"constant reduction");
    report.polynomial_nodes++;report.mod_constant_checks++;
    return {P,D,L,degree};
  }
  function syl(P,T){
    let D=P.length-1,q=T.length-1,N=D+q;
    return Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>j<q?(P[i-j]??0n):(T[i-(j-q)]??0n)));
  }
  function det(a){
    a=a.map(x=>x.slice());let n=a.length,sign=1n,last=1n;
    if(!n)return 1n;
    for(let k=0;k<n-1;k++){let i=k;while(i<n&&a[i][k]===0n)i++;if(i===n)return 0n;if(i!==k){[a[i],a[k]]=[a[k],a[i]];sign=-sign}
      let pivot=a[k][k];for(i=k+1;i<n;i++){for(let j=k+1;j<n;j++){let v=a[i][j]*pivot-a[i][k]*a[k][j];ck(v%last===0n,"Bareiss");a[i][j]=v/last}a[i][k]=0n}last=pivot}
    return sign*a[n-1][n-1];
  }
  function rankmod(a,m){
    a=a.map(row=>row.map(x=>mod(x,m)));let N=a.length,rank=0;
    for(let j=0;j<N;j++){let i=rank;while(i<N&&a[i][j]===0n)i++;if(i===N)continue;[a[i],a[rank]]=[a[rank],a[i]];let v=a[rank][j];for(let k=rank+1;k<N;k++){let w=a[k][j];for(let l=j;l<N;l++)a[k][l]=mod(v*a[k][l]-w*a[rank][l],m)}rank++}return rank;
  }
  function make(beta,g,depth){
    let kids=depth?Array.from({length:rand(3)},()=>make(beta,g,depth-1)):[];
    let b=1+rand(4),d=rand(3);
    if(beta===2n){if((b+d)%2===0)b++;if(!kids.length&&b===1&&d===0)b=3;}
    else {d=1+rand(3);}
    let v=row(beta,g,b,d,kids,beta===5n&&rand(2)===0);
    if(rand(3)!==0){
      let word=Array.from({length:1+2*rand(2)},()=>beta===2n?[1+2*rand(2),0]:[1+rand(3),1+rand(2)]);
      v=block(beta,g,word,1+rand(3),v);
    }return v;
  }
  for(let t=0;t<240;t++){
    let beta=t%2?2n:5n,g=7n-beta,ell=beta===2n?3n:2n,kap=beta===2n?3:1,u=1+rand(7);
    let tree=make(beta,g,2),z=poly(tree,beta,g,ell,u,kap);report.synthetic_trees++;
    if(z.degree>0&&z.degree<=18){let q=1+rand(5),r=rand(q),T=Array(q+1).fill(0n);T[0]=1n;T[q]=pow(beta,r);let A=syl(z.P,T);
      ck(rankmod(A,ell)===A.length,"modular rank");report.independent_modular_rank++;
      let res=det(A);ck(res!==0n&&mod(res,ell)!==0n,"nonzero resultant");ck(abs(res)<=pow(beta,q*z.L+z.degree*(r+1)),"Hadamard");report.exact_resultants++;
    }
  }
  function prime(p){if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true}
  function minusExponent(beta,p){let x=1n;for(let n=1;n<=1000;n++){x=x*beta%p;if(x===p-1n)return n;if(x===1n)return 0}return 0}
  for(let beta of [2n,5n]){
    let g=7n-beta,ell=beta===2n?3n:2n,kap=beta===2n?3:1;
    for(let b=1;b<=9;b++)for(let d=0;d<=3;d++){
      if(beta===5n&&d===0)continue;
      let leaf=row(beta,g,b,d,[],beta===5n);
      if(leaf.p>100000n||leaf.p===2n||leaf.p===3n||leaf.p===5n||!prime(leaf.p))continue;
      let trees=[];
      if(beta===5n)trees.push(leaf);
      else if(mod(leaf.p,3n)===1n)for(let h of [1,3,5]){
        for(let l=1;l<=4;l++){
          let tree=block(beta,g,[[h,0]],l,leaf);
          if(tree.p>100000n||!prime(tree.p)||tree.p===5n)break;
          trees.push(tree);
        }
      }
      for(let tree of trees){
        let n=minusExponent(beta,tree.p);if(!n)continue;
        let total=tree===leaf?b:tree.b+b;
        while(n<total)n+=2*minusExponent(beta,tree.p);
        let u=tree.b,z=poly(tree,beta,g,ell,u,kap);
        ck(z.degree===1&&mod(pow(beta,n)+1n,tree.p)===0n,"actual source");
        let q=Math.floor(n/u),r=n%u,A=z.P[1],C=z.P[0];
        let res=pow(A,q)+pow(beta,r)*pow(-C,q);
        ck(res!==0n&&res%tree.p===0n&&mod(res,ell)!==0n,"actual linear resultant");
        ck(abs(res)<=pow(beta,q*z.L+r+1),"actual bound");
        report.actual_prime_source_controls++;report.actual_linear_resultant_controls++;
        if(z.P.every(x=>x>0n))report.positive_coeff_no_positive_root++;
      }
    }
  }
  ck(det(syl([1n,1n],[1n,1n]))===0n,"negative control");
  for(let trial=0;trial<300;trial++){
    let n=20+rand(300),t=1+rand(3),m=1+rand(4),remaining=n,groups=[];
    for(let i=0;i<m;i++){let bs=[],cnt=1+rand(3);for(let j=0;j<cnt;j++){let b=rand(remaining+1);bs.push(b);remaining-=b;}groups.push(bs)}
    let K=groups.reduce((s,x)=>s+x.length,0),k=Math.max(...groups.map(x=>x.length));
    let Q=4*t*K,M=pow(BigInt(Q),k),qD=0n,qL=0n,B=0n;
    for(let bs of groups){
      let q=1,js;
      for(;q<=Q**bs.length;q++){
        js=bs.map(b=>Math.floor((q*b+Math.floor(n/2))/n));
        if(bs.every((b,i)=>Math.abs(q*b-n*js[i])*Q<n))break;
      }
      ck(q<=Q**bs.length,"Dirichlet");
      let u=Math.floor(n/q),D=js.reduce((s,x)=>s+x,0),ds=bs.map((b,i)=>b-js[i]*u),base=BigInt(1+rand(30));
      for(let i=0;i<bs.length;i++)ck(BigInt(Math.abs(ds[i]))*BigInt(q*Q)<=BigInt(n+q*Q*js[i]),"offset");
      ck(BigInt(D*n*Q)<=BigInt(q*Q*bs.reduce((s,x)=>s+x,0)+bs.length*n),"degree budget");
      let L=base+BigInt(ds.reduce((s,x)=>s+Math.abs(x),0));
      B+=base;qL+=BigInt(q)*L;qD+=BigInt(q*D);report.local_approximations++;
    }
    ck(qD*BigInt(Q)<=M*M*BigInt(Q)+M*BigInt(K),"aggregate degree");report.aggregate_degree_checks++;
    ck((qL+qD)*BigInt(Q)<=M*B*BigInt(Q)+BigInt(K*n)+2n*(M*M*BigInt(Q)+M*BigInt(K)),"aggregate budget");
    report.aggregate_budget_checks++;report.approximate_profiles++;
  }
  return report;
};
console.log(JSON.stringify(audit(),null,2));
