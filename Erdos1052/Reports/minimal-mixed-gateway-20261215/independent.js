const prod=a=>a.reduce((s,x)=>s*x,1n),sum=a=>a.reduce((s,x)=>s+x,0n);
function ok(x){if(!x)throw Error('failed');}
function prime(n){if(n<2n)return false;for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;return true;}
let ms=[];for(let h=2n;h<=17n;h++){let n=2n**h-1n;if(prime(n))ms.push(n);}
ok(ms.join()==='3,7,31,127,8191,131071');
let pq=a=>[prod(a),sum(a.map((_,i)=>prod(a.filter((_,j)=>i!==j))))];
let [P,Q]=pq(ms),[P5,Q5]=pq(ms.slice(1)),C=2n**38n,B=2n**50n,Z=2n**35n;
ok(5n**21n<B&&B<5n**22n);
ok((10n*P-2n)*Q>C*P);ok((10n*P5-2n)*Q5>C*P5);
for(let [h,d] of [[11n,23n],[23n,47n],[29n,233n],[37n,223n]])ok((2n**h-1n)%d===0n);
function lt(ts,rn,rd){let den=prod(ts.map(t=>t[1]));return sum(ts.map(([n,d])=>n*(den/d)))*rd<rn*den;}
let terms=[[1n,2n**37n],[1n,5n**41n],[42n,25n*C],[173n,2n*(B-2n)]];
ok(lt([...terms,[4n,7n*2n**41n]],1n,2n*Z));
ok(lt([[1n,2n**37n],[1n,2n**38n],[42n*P,25n*(6n*P-2n)*Q]],1n,2n*Z));
console.log(P.toString(),Q.toString(),P5.toString(),Q5.toString(),'PASS');
