const A=[246241,123121,61561,30781,15391],B=[279073,139537];
const P=[3,7,11,13,19,37,79,109,157,313];
const ok=x=>{if(!x)throw Error('assertion')};
function fac(n){n=BigInt(n);let f=[];for(let d=2n;d*d<=n;d++)while(n%d===0n){f.push(Number(d));n/=d}if(n>1n)f.push(Number(n));return f}
const H=[ [...A,13],[...A,37],[...B,7,13],[...B,9967,7],[...B,9967,89,3] ];
const U=[...new Set(H.flat())].sort((a,b)=>a-b);
const all=[...new Set([...U,...P,5,41])];for(const p of all)ok(fac(p).join()==String(p));
const eq=(n,f)=>ok(fac(n).sort((a,b)=>a-b).join()==f.sort((a,b)=>a-b).join());
// Factor the small edges independently; certify large source via exact multiplication.
ok((2n**54n+1n)==[5,13,37,109,A[0],B[0]].reduce((x,p)=>x*BigInt(p),1n));
for(let i=0;i+1<A.length;i++)eq(A[i]+1,[2,A[i+1]]);
eq(A.at(-1)+1,[2,2,2,2,2,13,37]);eq(B[0]+1,[2,B[1]]);eq(B[1]+1,[2,7,9967]);eq(9968,[2,2,2,2,7,89]);eq(90,[2,3,3,5]);eq(14,[2,7]);
const hits=t=>H.every(h=>t.some(p=>h.includes(p)));ok(!U.some(p=>hits([p])));
let pairs=0;for(let i=0;i<U.length;i++)for(let j=i+1;j<U.length;j++)if(hits([U[i],U[j]])){pairs++;ok(A.includes(U[i])&&B.includes(U[j])||B.includes(U[i])&&A.includes(U[j]))}ok(pairs===A.length*B.length);
eq(2n**18n+1n,[5,13,37,109]);eq(5n**4n+1n,[2,313]);eq(2n**10n+1n,[5,5,41]);eq(42,[2,3,7]);
eq(110,[2,5,11]);eq(12,[2,2,3]);eq(38,[2,19]);eq(20,[2,2,5]);eq(314,[2,157]);eq(158,[2,79]);eq(80,[2,2,2,2,5]);
let f=P.flatMap(p=>fac(p+1));ok(f.filter(p=>p===2).length===18);ok(f.filter(p=>p===5).length===3);
let num=P.reduce((x,p)=>x*BigInt(p+1),1n),den=P.reduce((x,p)=>x*BigInt(p),1n);ok(num*16410277n===den*32768000n);ok(num*(2n**18n+1n)*(5n**4n+1n)===2n*den*2n**18n*5n**4n);
ok(1000000n*(246241n+279073n)>7n*246241n*279073n);
console.log('prime certificates',all.length);console.log('minimum hitting sets',pairs,'all A x B');console.log('core v2=18 v5=3 abundance 32768000/16410277');console.log('PASS');
