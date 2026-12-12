const result=(function replay(){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const F=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return [a/g,b/g]};
  const mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]);
  const P=xs=>xs.reduce(mul,F(1));
  const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
  const eq=(a,b)=>!lt(a,b)&&!lt(b,a);
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const prime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
  const pp=n=>{if(prime(n))return true;for(let p=2;p*p<=n;p++)if(prime(p)){let t=p*p;while(t<n)t*=p;if(t===n)return true}return false};
  let all=[],core=[],extra=[];
  for(let h=1;h<=8;h++)for(let w=1;w<=4;w++){let z=2**h*5**w-1;all.push(F(z+1,z-1));if(pp(z)){if(prime(z))core.push(F(z+1,z-1));else extra.push(z)}}
  assert(extra.join(",")==="9,49"&&core.length===9,"grid");
  const D=320000n,N=880n,tail=F(D,D-N),G=F(851,500),M=F(233,200);
  assert(lt(P([...all,tail]),G)&&lt(P([...core,tail]),M),"envelope");
  assert([21,85,171,51,77].every(n=>!pp(n)),"path exclusions");
  const C3=F(3,2),C7=F(64,51),P3=P([F(128,126),F(768,767)]),P2=mul(F(32,30),P3),P1=mul(F(8,6),P2);
  const caps=[[P([F(4,3),F(18,16)]),C3],[P([F(4,3),F(12,11),F(66,64)]),C3],[P([F(4,3),F(12,11),F(44,43),F(258,256)]),C3],[P([F(8,7),F(28,26)]),C7],[P([F(8,7),F(14,13),F(104,102)]),C7]];
  assert(caps.every(([x,y])=>!lt(y,x)),"caps");
  const rows=[[P1,M,F(25,24)],[C3,P2,M,F(25,24)],[P2,M,F(5,4),F(25,24)],[C7,P2,M,F(5,4)],[F(4,3),C7,P3,M]];
  const sources=(a,e)=>[F(2n**BigInt(a)+1n,2n**BigInt(a)),F(5n**BigInt(e)+1n,5n**BigInt(e))];
  for(const [a,e] of [[7,5],[8,4]])for(const r of rows)assert(lt(P([...r,...sources(a,e)]),F(2)),"base comparisons");
  assert(lt(P([F(9,8),F(26,25),G]),F(2))&&lt(P([F(33,32),F(26,25),G,P2]),F(2)),"harmonic comparisons");
  for(const [a,e,b0] of [[7,5,5000],[8,4,5000],[7,41,3000]]){let b=BigInt(b0);let c=P([F(b*b+1n,b*b),F(2n*(b-1n),2n*(b-1n)-5n)]);for(const r of rows)assert(lt(P([...r,...sources(a,e),c]),F(2)),"perturbation")}
  return {grid_cells:32,composite_prime_powers:extra,prime_labels:core.length,path_exclusions:5,path_caps:5,single_hub:10,harmonic:2,perturbation:15};
})();
console.log(JSON.stringify(result));
