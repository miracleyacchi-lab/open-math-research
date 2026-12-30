// Node.js: node replay.js OriginalMarks.json. Exact chart columns, GF1009 elimination.
const fs=require('fs');for(const z of JSON.parse(fs.readFileSync(process.argv[2],'utf8'))){
 const {dims,p,N,marks,mod}=z;const coords=Array.from({length:N},(_,i)=>{const q=[];for(let d=3;d>=0;d--){q[d]=i%dims[d];i=Math.floor(i/dims[d]);}return q});const inv=Array(mod);inv[1]=1;for(let i=2;i<mod;i++)inv[i]=(mod-Math.floor(mod/i)*inv[mod%i]%mod)%mod;
 const piv=Array(N).fill(null);let rank=0,cols=0;
 for(const mark of marks)for(let f=0;f<4;f++)for(let u=0;u<dims[f];u++){if(f>0&&!u)continue;const col=Int32Array.from(coords,q=>{if(q[f]!==u)return 0;let x=1;for(let g=0;g<4;g++)if(g!==f)x=x*mark[g][q[g]]%mod;return x;});cols++;for(let k=0;k<N;k++){let z=col[k];if(!z)continue;if(!piv[k]){for(let l=k;l<N;l++)col[l]=col[l]*inv[z]%mod;piv[k]=col;rank++;break}for(let l=k;l<N;l++){let w=col[l]-z*piv[k][l]%mod;if(w<0)w+=mod;col[l]=w;}}}
 if(rank!==Math.min(N,cols)||marks.length!==p)throw Error("wrong rank");console.log(JSON.stringify({dims,p,N,cols,rank,mod}));
}