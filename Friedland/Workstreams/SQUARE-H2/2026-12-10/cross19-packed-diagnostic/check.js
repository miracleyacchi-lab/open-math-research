// Reproduce from original CrossTile019.lean (blob b21056972dba12b44c243fe12cdf4f739a3d5538).
const fs=require('node:fs');
const s=fs.readFileSync(process.argv[2],'utf8');
const arr=k=>s.match(new RegExp(k+" := #\\[([\\s\\S]*?)\\]"))[1].match(/\d+/g).map(Number);
const inv=s.match(/private def inv19 : Array ℤ := #\[([\s\S]*?)\]/)[1].match(/\d+/g).map(Number);
const rx=arr("rx"),ry=arr("ry"),py=arr("py"),pz=arr("pz");
const n=36,B=360002n;
const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,k)=>{
 const x=Math.floor(i/12),y=Math.floor(i/2)%6,z=i%2;
 if(k<18){const t=Math.floor(k/2),l=k%2;return l===z?rx[3*t+x]*ry[6*t+y]%101:0;}
 const t=Math.floor((k-18)/3),l=(k-18)%3;return l===x?py[t*6+y]*pz[t*2+z]%101:0;
}));
const codes=Array.from({length:n},(_,k)=>{let x=0n;for(let j=n-1;j>=0;j--)x=x*B+BigInt(inv[k*n+j]);return x;});
let max=0,checks=0;
for(let i=0;i<n;i++){let packed=0n;for(let k=0;k<n;k++)packed+=BigInt(A[i][k])*codes[k];for(let j=0;j<n;j++){let dot=0;for(let k=0;k<n;k++)dot+=A[i][k]*inv[k*n+j];max=Math.max(max,dot);if(dot>=Number(B)||dot%101!==Number(i===j)||packed%B!==BigInt(dot))throw Error("verification failed");packed/=B;checks++;}if(packed)throw Error("carry");}
console.log(JSON.stringify({checks,max,base:Number(B)}));
