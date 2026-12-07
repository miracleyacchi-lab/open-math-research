function audit(){
 const checks={thresholds:0,pureLeaf:0,unary:0,largeSyntheticUnary:0,lock:0,periodic:0,actualPrefix:0,actualEdge:0}; 
 const pow=(n)=>1n<<BigInt(n);const ok=(b,msg)=>{if(!b)throw Error(msg)};
 const under=(delta,k,D)=>delta>0n&&delta**16n<=D**16n*pow(k);
 for(let d=0;d<=64;d++)for(let i=0;i<64;i++){let k=256*(d+1)+i*17;ok(15*(k+1)>k+16*(d+1),"h");ok(16*(k-2)>32*d+3*k+1,"leaf");ok(k>=160*d+80,"eligible");ok(3*k>80*d+200,"lock");checks.thresholds++}
 for(let k=1;k<=120;k++)for(let h=2;h<=16;h++){let q=pow(h)-1n;for(let d=1n;d<=21n;d+=2n){let dp=q*d-pow(k);if(dp>0){ok(dp>=(q-1n)/2n,"leaf residue");if(k>=2)ok(4n*d*dp>pow(k),"leaf product");checks.pureLeaf++}}}
 function unary(k,h,q,A,d,dp,D,large){
  ok(A*q===pow(k)+d&&dp===pow(h)*d-A,"update");
  if(h<=k&&dp>0){let z=d*q-pow(k-h);ok(z>0n&&pow(h)*z===d+dp*q,"z");ok(A<=d*d+d*dp*q,"cofactor");checks.unary++}
  if(large&&under(d,k,D)&&under(dp,k+h,D)){
   ok(h<=k,"large h");ok(q**5n>pow(2*k),"eligibility");ok(A**5n<pow(2*(k+h)),"lock product");checks.largeSyntheticUnary++;checks.lock++;
  }
 }
 for(let k=1;k<=18;k++)for(let q=3n;q<=99n;q+=2n){let A=pow(k)/q+1n;if(A%2n===0n)A++;let d=A*q-pow(k);for(let h=1;h<=Math.min(k,12);h++){let dp=pow(h)*d-A;if(dp>0)unary(k,h,q,A,d,dp,1n,false)}}
 for(let m=1;m<=12;m++){let A=pow(m)+1n;for(let t=1;t<=12;t++){let j=2*t+1,k=m*j+2*m*128;let q=(pow(k)+1n)/A;ok(q*A===pow(k)+1n,"synthetic quotient");let h=m+1,dp=pow(h)-A;unary(k,h,q,A,1n,dp,1n,k>=256);}}
 for(let A=1n;A<=41n;A+=2n)for(let d=1n;d<=A;d+=2n)for(let h=1;h<=6;h++){let dp=pow(h)*d-A;if(dp<1n||dp>A)continue;let z=A+dp,hh=0;while(z%2n===0n){z/=2n;hh++}ok(z===d&&hh===h,"unique predecessor");checks.periodic++}
 function factor(x){let fs=[];for(let p=2n;p*p<=x;p++)if(x%p===0n){let h=0;while(x%p===0n){x/=p;h++}fs.push([p,h]);}if(x>1n)fs.push([x,1]);return fs;}
 function forest(base,n){let roots=factor(base**BigInt(n)+1n).filter(([p])=>p!==2n&&p!==5n).map(([p,h])=>{ok(h===1,"source square");return p});let seen=new Map();function visit(p){ok(!seen.has(String(p)),"reuse");let fs=factor(p+1n),row={p,h:fs.find(([q])=>q===2n)?.[1]??0,w:fs.find(([q])=>q===5n)?.[1]??0,children:fs.filter(([q])=>q!==2n&&q!==5n).map(([q,h])=>{ok(h===1,"child square");return q})};seen.set(String(p),row);row.children.forEach(visit)}roots.forEach(visit);return [...seen.values()].sort((a,b)=>a.p<b.p?-1:1)}
 const controls=[];
 for(let [a,e] of [[2,1],[6,1],[18,4]]){let f2=forest(2n,a),f5=forest(5n,e);let all=[...f2,...f5],ids=new Set(all.map(r=>String(r.p)));ok(ids.size===all.length,"disjoint");let lhs=(pow(a)+1n)*(5n**BigInt(e)+1n),rhs=pow(a+1)*5n**BigInt(e);for(let r of all){lhs*=r.p+1n;rhs*=r.p}ok(lhs===rhs,"E");let X=e-f5.reduce((s,r)=>s+r.w,0),Y=f5.reduce((s,r)=>s+r.h,0);let orderCount=0,minD=null,maxDelta=0n;function rec(k,K,R,used,peak){let prod=R.reduce((s,q)=>s*q,1n),d=5n**BigInt(K)*prod-pow(k);ok(d>0n&&d%2n===1n,"positive odd");checks.actualPrefix++;if(d>maxDelta)maxDelta=d;let D=1n;while(!under(d,k,D))D*=2n;let lo=D/2n,hi=D;while(hi-lo>1n){let mid=(hi+lo)/2n;if(under(d,k,mid))hi=mid;else lo=mid}if(hi>peak)peak=hi;
 if(used.size===f2.length){ok(k===a&&d===1n,"terminal");orderCount++;if(minD===null||peak<minD)minD=peak;return}
 for(let r of f2){let id=String(r.p);if(used.has(id)||!r.children.every(q=>R.includes(q)))continue;let Q=r.children.reduce((s,q)=>s*q,1n),next=R.filter(q=>!r.children.includes(q)).concat([r.p]),d2=5n**BigInt(K-r.w)*next.reduce((s,q)=>s*q,1n)-pow(k+r.h);ok(d2===pow(r.h)*d-5n**BigInt(K-r.w)*prod/Q,"actual update");checks.actualEdge++;let u=new Set(used);u.add(id);rec(k+r.h,K-r.w,next,u,peak)}
 }
 rec(Y,X,[],new Set(),1n);controls.push({a,e,X,Y,binaryVertices:f2.length,orderCount,minIntegerD:String(minD),maxObservedDefect:String(maxDelta)});
 }
 return {checks,controls,scope:"Exact integer arithmetic; synthetic unary profiles are not H2 candidates. All actual E controls are outside H2. No finite test is a universal proof."};
}
console.log(JSON.stringify(audit(), null, 2));
