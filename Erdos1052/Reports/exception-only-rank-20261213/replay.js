const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};let profiles=0,residues=0,matched=0;
for(let h=2;h<=15;h++)for(let r=0;r<=23;r++){
let H=2n**BigInt(h),R=2n**BigInt(r),M=H*R,g=gcd(M-1n,M-H+1n),A=(M-1n)/g,d=(M-H+1n)/g;
if(gcd(A,d)!==1n||H*(R*d-(R-1n)*A)-A!==d)throw Error("cycle");
profiles++;let x=1n%A;for(let k=0;k<h+r;k++){let ok=(x+d)%A===0n;if(ok!==((r+1)%(h-1)===0&&k===1))throw Error("residue");residues++;if(ok)matched++;x=2n*x%A;}
}
console.log(JSON.stringify({profiles,residues,matched}));
