// Independent enumeration: integer frontier product and positive defect, not rational abundances.
const RSET=[11,23,29,47,59];
const small=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n,61n,67n,71n,73n,79n,83n,89n,97n];
const prod=a=>a.reduce((s,x)=>s*x,1n);
function vp(n,p){let k=0;while(n%p===0n){n/=p;k++}return k}
function modpow(a,k,p){let x=1n;a%=p;while(k){if(k&1n)x=x*a%p;a=a*a%p;k>>=1n}return x}
// Every rejection is by divisibility or a strong probable-prime compositeness witness.
// Accepting a composite cannot invalidate an exhaustive exclusion.
function maybeprime(p){if(p<2n)return false;for(let q of small)if(p%q===0n)return p===q;
 let d=p-1n,s=0;while(!(d&1n)){d>>=1n;s++}
 for(let a of [2n,3n,5n,7n,11n,13n,17n]){let x=modpow(a,d,p);if(x===1n||x===p-1n)continue;let ok=false;for(let j=1;j<s;j++){x=x*x%p;if(x===p-1n){ok=true;break}}if(!ok)return false;}return true;
}
function eligible(X){let V=5n**BigInt(X),Y=V.toString(2).length-1,U=1n<<BigInt(Y);let a=[];
 if(8n*V<13n*U&&RSET.some(r=>3n*BigInt(r)*V>4n*BigInt(r+1)*U))a.push([11,2]);
 for(let r of RSET)if(2n*U*39n*BigInt(r)>V*64n*BigInt(r+1))a.push([r,5]);return a;
}
function run(X,r,side,limit){let V=5n**BigInt(X),Y=V.toString(2).length-1,rb=BigInt(r);
 let initial=[7n,13n];if(side===5){initial.push(3n);if(r===11)initial.push(11n)}
 let H=initial.reduce((s,p)=>s+vp(p+1n,2n),0),W=initial.reduce((s,p)=>s+vp(p+1n,5n),0);
 let open=side===5?[r===11?11n:3n]:[];
 let R=13n*prod(open),E=5n**BigInt(X+W),A=H<=Y?R<<BigInt(Y+1-H):0n;
 let nodes=0,terminal=0,candidates=0,survivors=[],truncated=false;
 function visit(last,H,W,open,R,E,pending){if(truncated)return;if(++nodes>limit){truncated=true;return}if(H>Y)return;
   let left=Y-H,A=R<<BigInt(left+1),D=A-E;if(D<=0n)return;
   if(pending&&E*BigInt(r+1)>=A*rb)return;
   if(!left){terminal++;let e=X+W;if(!pending&&e>=41&&e%4===2&&open.every(p=>p%4n===1n&&p!==rb)&&D===1n)survivors.push([e,open.map(String)]);return;}
   let hi=BigInt(left+1)*A/D;if(pending&&hi>rb)hi=rb;if(hi<=last)return;
   // Enumerate all subsets without JS 32-bit bitmask truncation.
   function split(i,d,kids,rest){if(truncated)return;if(i<open.length){split(i+1,d,kids,[...rest,open[i]]);split(i+1,d*open[i],[...kids,open[i]],rest);return;}
     let used3=kids.includes(3n),quot=R/d;
     for(let h=1;h<=left;h++){let x=d<<BigInt(h);if(x-1n>hi)break;
       let Q=quot<<BigInt(left+1-h);
       // Final step: exact equation 5^w D = Q+1, so only one w can work.
       if(h===left){let rhs=Q+1n;if(rhs%D!==0n)continue;let k=rhs/D,w=0;while(k%5n===0n){k/=5n;w++;}if(k!==1n)continue;
         let p=x*(5n**BigInt(w))-1n;if(p<=last||p>hi||p===rb||p%3n!==1n||used3||p%4n!==1n||rest.some(q=>q%4n!==1n||q===rb)||pending)continue;
         candidates++;if(maybeprime(p))visit(p,H+h,W+w,[...rest,p],quot*p,E*5n**BigInt(w),false);continue;}
       for(let w=0;x-1n<=hi;x*=5n,w++){
         let p=x-1n;if(p<=last||p===5n)continue;
         if(!((pending&&p===rb&&used3)||(p%3n===1n&&p!==rb&&!used3)))continue;
         // New positive defect: 5^w D - Q.
         if(5n**BigInt(w)*D<=Q)continue;
         candidates++;if(maybeprime(p))visit(p,H+h,W+w,[...rest,p],quot*p,E*5n**BigInt(w),pending&&p!==rb);
       }
     }
   }split(0,1n,[],[]);
 }
 if(A>E)visit(13n,H,W,open,R,E,side===5&&r!==11);
 return {status:truncated?'limit':survivors.length?'survivors':'excluded',nodes,terminal,candidates,survivors};
}
let cap=Number(process.argv[2]||15),limit=Number(process.argv[3]||1000000),ex=[];
for(let X=1;X<=cap;X++){let ok=true;for(let [r,side] of eligible(X)){let ans=run(X,r,side,limit);console.log(JSON.stringify([X,r,side,ans]));if(ans.status!=='excluded')ok=false;}if(ok)ex.push(X)}console.log('excluded',JSON.stringify(ex));
