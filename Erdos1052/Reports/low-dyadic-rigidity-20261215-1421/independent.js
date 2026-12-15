// independent finite-state DFS, and direct known factorizations
const C={crt:0,paths:0,mod7:0,forests:0};
for(let x=1;x<15;x++)if(x%3===1&&x%5>=1&&x%5<=3)for(let h=1;h<=4;h++){
 const y=(2**h*x-1)%15;
 if(y%3===1&&y%5>=1&&y%5<=3){if(h%2!==1||y%5<x%5||(x%5===2&&y%5===2))throw Error('transition');}C.crt++;
}
function walk(x,steps,eights,loops){if(eights>7)throw Error('eight budget');C.paths++;if(steps===12)return;
 for(const m of [2,8]){const y=(m*x-1)%5;if(y<1||y>3)continue;const l=y===3&&x===3&&m===8?loops+1:0;if(l>6)continue;walk(y,steps+1,eights+(m===8?1:0),l);}}
for(let x=1;x<=3;x++)walk(x,0,0,0);
for(let x=0;x<7;x++){let y=x,ok=false;for(let j=1;j<=7;j++){y=(8*y+6)%7;if(!y)ok=true;}if(!ok)throw Error('mod7');C.mod7++;}
const data=[[[2,1],[3,1]],[[2,2],[3,1],[5,1]],[[2,1],[3,2],[5,1]],[[2,6],[3,1],[5,1],[7,1],[13,1]],[[2,18],[5,4],[3,1],[7,1],[11,1],[13,1],[19,1],[37,1],[79,1],[109,1],[157,1],[313,1]]];
for(const fs of data){const S=fs.filter(([p,e])=>p===2||e>1).map(([p])=>p),P=fs.filter(([p])=>!S.includes(p)).map(([p])=>p);let num=1n,den=1n;for(const[p,e]of fs){const z=BigInt(p)**BigInt(e);num*=z+1n;den*=z;}if(num!==2n*den)throw Error('known solution');
 const ch=p=>P.filter(q=>(p+1)%q===0);const seen=new Set();function visit(p,U){if(seen.has(p))throw Error('owner');seen.add(p);U.push(p);for(const q of ch(p))visit(q,U);}
 function counts(U){let L=0,K=0,B=0;for(const p of U){if(ch(p).length===0){L++;continue;}let t=p+1,smooth=1;for(const r of S)while(t%r===0){t/=r;smooth*=r;}if(smooth!==2)K++;if(smooth%32===0||(smooth/(smooth&-smooth))>1)B++;}if(B>K||K>17*L+9*B+(S.length===2&&S.includes(5)?18:36))throw Error('count');C.forests++;}
 for(const s of S){let U=[];const z=BigInt(s)**BigInt(fs.find(([p])=>p===s)[1])+1n;for(const p of P)if(z%BigInt(p)===0n)visit(p,U);counts(U);}if(seen.size!==P.length)throw Error('coverage');counts(P);}
console.log(C);
