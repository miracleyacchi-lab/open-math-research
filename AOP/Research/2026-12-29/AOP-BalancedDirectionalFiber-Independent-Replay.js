// Exact independent replay of the literal seed (standalone JS, no dependencies)
const data=[[0,[966,410,72],[1000,596,899]],[0,[336,389,736],[140,780,553]],[0,[454,345,868],[612,325,92]],[1,[224,225,537],[987,489,246]],[1,[712,212,40],[245,483,616]],[1,[995,403,139],[674,218,935]],[2,[448,701,12],[550,670,308]],[2,[821,108,101],[132,327,1005]],[2,[866,89,89],[13,929,925]]];
const p=1009, mod=x=>((x%p)+p)%p;
const pow=(a,n)=>{let r=1;while(n){if(n&1)r=mod(r*a);a=mod(a*a);n>>=1;}return r};
const A=[];for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++){const t=[i,j,k],row=[];for(const [o,u,v] of data){const [b,c]=[0,1,2].filter(x=>x!==o);for(let d=0;d<3;d++)row.push(t[o]===d?mod(u[t[b]]*v[t[c]]):0);}A.push(row);}
let det=1,rank=0,piv=[];for(let j=0;j<27;j++){let i=rank;while(i<27&&!A[i][j])i++;if(i===27)continue;if(i!==rank){[A[rank],A[i]]=[A[i],A[rank]];det=mod(-det);}const g=A[rank][j];det=mod(det*g);piv.push(g);for(let r=rank+1;r<27;r++){const x=mod(A[r][j]*pow(g,p-2));for(let k=j;k<27;k++)A[r][k]=mod(A[r][k]-x*A[rank][k]);}rank++;}
if(rank!==27||det!==689)throw Error("Seed replay mismatch");
console.log(JSON.stringify({p,rank,det,pivots:piv}));
