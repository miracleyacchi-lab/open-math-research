// Node.js exact integer replay: node verifier.js templates.json
const fs=require('fs'); const cert=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
function check(b,kind){
 const base=b%2===0?8:7;
 let arr=cert[kind+'Base'][base].map(e=>({...e}));
 for(let c=base;c<b;c+=2)for(const a of cert[kind+'Append']){
  const e={...a};for(const f of kind==='low'?['p','q','r','s']:['p','q','z'])e[f]=[a[f][0],a[f][1],a[f][2]+c];arr.push(e);
 }
 const used=new Set();
 function add(v){if(v[0]<0||v[0]>1||v[1]<0||v[1]>2||v[2]<0||v[2]>=b)throw Error('out');if(v.filter(x=>x!==0).length<=1)throw Error('lowstar');if(kind==='cross'&&v.filter(x=>x!==1).length<=1)throw Error('crossstar');const k=v.join(',');if(used.has(k))throw Error('duplicate');used.add(k);}
 for(const e of arr){
  if(e.p.some((v,i)=>v===e.q[i]))throw Error('not opposite');
  add(e.p);add(e.q);
  if(kind==='low'){
   if(e.f===e.g)throw Error('same axis');
   if(e.r.some((v,i)=>v!==(i===e.f?e.q[i]:e.p[i]))||e.s.some((v,i)=>v!==(i===e.g?e.p[i]:e.q[i])))throw Error('wrong arm');
   add(e.r);add(e.s);
  }else{
   if(e.z.some((v,i)=>v!==e.p[i]&&v!==e.q[i]))throw Error('wrong cube');add(e.z);
  }
 }
 if(arr.length!==b+(kind==='low'?1:0))throw Error('count');
 const n=kind==='low'?5*b-3:4*b-6,left=n-used.size;
 if(left!==b-(kind==='low'?7:6))throw Error('left count');
 return {b,kind,count:arr.length,used:used.size,left};
}
function rankFor(b,seed,pmod=1009){
 const dims=[2,3,b,2*b-1],r=4*b-3,N=dims.reduce((a,x)=>a*x,1),S=dims.reduce((a,x)=>a+x-1,1);
 let rng=seed>>>0;const rand=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%pmod};
 const inv=Array(pmod).fill(0);inv[1]=1;for(let i=2;i<pmod;i++)inv[i]=(pmod-Math.floor(pmod/i)*inv[pmod%i]%pmod)%pmod;
 const coords=Array.from({length:N},(_,i)=>{const q=[];for(let d=dims.length-1;d>=0;d--){q[d]=i%dims[d];i=Math.floor(i/dims[d]);}return q});
 const piv=Array(N).fill(null);let rank=0,ncol=0;
 for(let j=0;j<r;j++){
  const marks=dims.map(n=>Array.from({length:n},(_,k)=>k===0?1:rand()));
  for(let f=0;f<4;f++)for(let u=0;u<dims[f];u++){
   if(f>0&&u===0)continue;
   const col=Int32Array.from(coords,q=>{if(q[f]!==u)return 0;let prod=1;for(let g=0;g<4;g++)if(g!==f)prod=prod*marks[g][q[g]]%pmod;return prod});
   ncol++;for(let k=0;k<N;k++){let x=col[k];if(!x)continue;if(!piv[k]){let iv=inv[x];for(let l=k;l<N;l++)col[l]=col[l]*iv%pmod;piv[k]=col;rank++;break;}else {const p=piv[k];for(let l=k;l<N;l++){let z=col[l]-x*p[l]%pmod;if(z<0)z+=pmod; col[l]=z;}}}
  }
 }
 return {b,dims,r,N,S,ncol,rank,seed,pmod};
}
for(const b of [7,8,9,10,25,100])for(const kind of ['low','cross'])console.log(JSON.stringify(check(b,kind)));
for(let b=3;b<=6;b++){const r=rankFor(b,20261230+b);if(r.rank!==r.N)throw Error('rank failure');console.log(JSON.stringify(r));}
