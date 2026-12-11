function replay(){
  function assert(b){if(!b)throw Error("regression failed")}
  function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
  function val(n,p){let a=0;while(n%p===0n){n/=p;a++}return a}
  function rank(A){let a=A.map(r=>r.map(BigInt)),r=0;for(let j=0;j<(a[0]?.length||0)&&r<a.length;j++){let i=r;while(i<a.length&&a[i][j]===0n)i++;if(i===a.length)continue;[a[r],a[i]]=[a[i],a[r]];for(let k=r+1;k<a.length;k++){let x=a[k][j],y=a[r][j];if(x===0n)continue;for(let l=j;l<a[k].length;l++)a[k][l]=y*a[k][l]-x*a[r][l];let g=a[k].reduce(gcd,0n);if(g>1n)a[k]=a[k].map(v=>v/g)}r++}return r}
  let shell=0,coset=0,known=[];
  for(let r=0;r<=12;r++)for(let m=Math.max(2,4*r);m<Math.max(2,4*r)+40;m++){assert(3n*BigInt(m+3)**BigInt(r)<=4n*BigInt(m+2)**BigInt(r));shell++}
  for(let a=0;a<=5;a++)for(let b=0;b<=5;b++){let list=[];for(let i=0;i<6;i++)for(let j=0;j<6;j++){let v=[a+i,b+j,1+i+2*j];let n=2n**BigInt(v[0])*3n**BigInt(v[1])*5n**BigInt(v[2]);list.push(n)}for(let m=1;m<=35;m++){let T=2n**BigInt(m);assert(list.filter(n=>n<=T).length<=(m+1)**2);coset++}}
  for(let n of [6n,60n,90n,87360n,146361946186458562560000n]){
    let z=n,ps=[],xs=[];for(let p=2n;p*p<=z;p++){if(z%p)continue;let x=1n;while(z%p===0n){z/=p;x*=p}ps.push(p);xs.push(x)}if(z>1n){ps.push(z);xs.push(z)}
    assert(xs.reduce((a,x)=>a*(x+1n),1n)===2n*n);
    let A=ps.map(p=>xs.map(x=>val(x+1n,p))), hubs=ps.map((p,i)=>p===2n||A[i].filter(x=>x>0).length>=2);
    let suppliers=new Set();A.forEach((row,i)=>{if(!hubs[i]){let j=row.findIndex(x=>x>0);assert(j>=0);suppliers.add(j)}});
    let free=xs.map((_,i)=>i).filter(i=>!suppliers.has(i)),leaf=free.filter(i=>!hubs[i]);
    function rr(js){return js.length<=1?0:rank(A.map(row=>js.slice(1).map(i=>row[i]-row[js[0]])))}
    let r=rr(xs.map((_,i)=>i)),P=suppliers.size,rf=rr(free),rl=rr(leaf);assert(P+rl<=P+rf&&P+rf<=r&&r<=P+hubs.filter(Boolean).length);known.push({n:String(n),r,P,rf,rl});
  }
  return {shell,coset,known};
}
console.log(JSON.stringify(replay()));
