// Reproduce the exact retained normalized even-square certificates.
// Only writes to a new directory, never edits a tracked proof.
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import * as normal from "./generate_square_h2_reduced.mjs";
import {render,eliminate} from "./convert_square_h2_literal_active.mjs";
import {chunkShape} from "./chunk_square_h2_shape.mjs";

function convertNormalized(p,name,normal,render,eliminate){
 const nb=p.a/2;let L,blocks=[];
 if(p.swaps.length!==nb)throw Error("unexpected normalized swap schema");
 for(let b=0;b<nb;b++){
  const x=normal.deriveBlock(p,b);L=x.L;const D=x.D;normal.auditShape(p,L,D,b);
  const A=normal.matrix(p,L,D,b),n=A.length,piv=eliminate(A.map(row=>row.slice()),null,n,false);
  if(piv.length!==n||piv.some(x=>!x))throw Error("noninvertible retained selected minor");
  const {rx,sx,own,coords,columns,yy,zz}=D,rev=Array(2*p.m*p.m).fill(0);
  coords.forEach((q,j)=>rev[q]=j);
  const yc=normal.range(p.r).map(t=>normal.pack(yy.slice(t*p.m,(t+1)*p.m),1009)),zc=normal.range(p.r).map(t=>normal.pack(zz.slice(t*p.m,(t+1)*p.m),1009));
  for(let j=0;j<own.length;j++)if(BigInt(yc[own[j]])!==1009n**BigInt(j)||BigInt(zc[own[j]])!==1009n**BigInt(j))throw Error("own factor encoding");
  const slopes=normal.range(p.m).map(j=>{let t=own[j]??0,g=L.groups[t];return L.owners[t]===b?rx[2*g+1]:L.owners[t]===b+1?L.scales[t]*sx[2*g+1]:0});
  blocks.push({b,k:own.length,n,rx,sx,own,coords,selected:columns,rev,yc,zc,slopes,pivotProduct:piv.reduce((s,v)=>s*v%1009,1)});
 }
 const out=render(p,name,L,blocks);
 return {...out,audit:blocks.map(b=>({b:b.b,dimension:b.n,nonzeroPivotProduct:b.pivotProduct,normalization:true,coverage:true,original_selected_columns:true,original_swaps:true}))}
}

const [name,dest,flag,block,...rest]=process.argv.slice(2);
if(rest.length || (flag!==undefined && (flag!=="--chunk-shape" || !/^\d+$/.test(block??""))))throw Error("optional argument: --chunk-shape BLOCK");
if(!/^EvenSeeded\d+_\d+$/.test(name??"")||!dest)throw Error("usage: node scripts/convert_square_h2_normalized_active.mjs CASE NEW_OUTPUT_DIR");
if(fs.existsSync(dest))throw Error("output exists");
const P="ResearchVerification/Friedland/SquareH2/";
const source=fs.readFileSync(P+name+"Input.lean","utf8"),p=normal.parsePlan(source);
const result=convertNormalized(p,name,normal,render,eliminate);
if(flag!==undefined){
 const b=Number(block);
 if(!Number.isSafeInteger(b)||b>=p.a/2)throw Error("shape block out of range");
 const f=result.files.find(f=>f.path===P+name+"Shape"+b+".lean");
 if(!f)throw Error("missing shape file");
 f.content=chunkShape(f.content,b);
}
const files=result.files.map(f=>({path:f.path,bytes:Buffer.byteLength(f.content),sha256:crypto.createHash("sha256").update(f.content).digest("hex")}));
if(files.some(f=>f.bytes>512*1024)||files.reduce((s,f)=>s+f.bytes,0)>2*1024*1024)throw Error("source storage guard; no files staged");
for(const f of result.files){const target=path.join(dest,f.path);fs.mkdirSync(path.dirname(target),{recursive:true});fs.writeFileSync(target,f.content,{flag:"wx"})}
fs.writeFileSync(path.join(dest,"imports.txt"),result.adds.join("\n")+"\n",{flag:"wx"});
fs.writeFileSync(path.join(dest,"audit.json"),JSON.stringify({case:name,input_sha256:crypto.createHash("sha256").update(source).digest("hex"),status:"external_exact_rank_only",blocks:result.audit,files},null,2)+"\n",{flag:"wx"});
console.log(JSON.stringify({case:name,status:"external_exact_rank_only",blocks:result.audit},null,2));
