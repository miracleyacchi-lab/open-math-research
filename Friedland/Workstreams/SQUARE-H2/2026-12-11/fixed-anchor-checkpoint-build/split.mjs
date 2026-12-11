import {readFileSync, writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {join} from 'node:path';
import {pruneUnusedResidualRows} from './prune.mjs';

// Generate transient Lean modules only. Never copy or change factors.
function split(src){
  const ns="ResearchVerification.Friedland.SquareH2.OddHeadCore912Fixed";
  const stem="OddHeadCore912Fixed";
  const opts="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n";
  const parts=src.split(opts);
  if(parts.length!==4 || !parts[0].includes("private def D : Data where")) throw Error("unexpected source structure");
  const [data,locals,stack,tail]=parts;
  const marker="\ntheorem square_12 :";
  const idx=tail.indexOf(marker);
  if(idx<0 || !tail.endsWith("end "+ns+"\n")) throw Error("unexpected endpoint");
  const cross=tail.slice(0,idx), endpoint=tail.slice(idx+1);
  const localMarker=" := by\n  intro b\n  fin_cases b <;> decide +kernel";
  if(!locals.trimEnd().endsWith(localMarker.trimEnd())) throw Error("unexpected locals proof");
  const statement=locals.slice(0,locals.indexOf(" := by\n"));
  if(!statement.startsWith("private theorem locals : ∀ b : Fin 4,\n    ") ||
      !stack.startsWith("private theorem stack :") || !cross.startsWith("private theorem crosses :")) throw Error("unexpected certificate statements");
  const prefix=(names)=>names.map(n=>"import ResearchVerification.Friedland.SquareH2."+stem+n+"\n").join("")+"\nnamespace "+ns+"\nopen HeadCoreFactorPort\n\n";
  const close="\nend "+ns+"\n";
  const out={};
  out[stem+"Data"]=data.replace(/^private (def|theorem) /gm,"$1 ")+close;
  for(let i=0;i<4;i++){
    const st=statement.replace("private theorem locals : ∀ b : Fin 4,\n    ","theorem local"+i+" :\n    ").replace(/\bb\b/g,"("+i+" : Fin 4)");
    out[stem+"Local"+i]=prefix(["Data"])+opts+st+" := by\n  decide +kernel\n\n#print axioms local"+i+"\n"+close;
  }
  out[stem+"Stack"]=prefix(["Data"])+opts+stack.replace("private theorem stack","theorem stack")+"\n#print axioms stack\n"+close;
  out[stem+"Crosses"]=prefix(["Data"])+opts+cross.replace("private theorem crosses","theorem crosses")+"\n#print axioms crosses\n"+close;
  out[stem]=prefix(["Local0","Local1","Local2","Local3","Stack","Crosses"])+statement+" := by\n  intro b\n  fin_cases b <;> first | exact local0 | exact local1 | exact local2 | exact local3\n\n"+endpoint;
  if(!out[stem].endsWith(endpoint)||!out[stem+"Data"].includes(data.slice(data.indexOf("  marks :="),data.indexOf("private def localOrders"))))throw Error("endpoint or factors changed");
  return out;
}

const [source, output] = process.argv.slice(2);
if(!source || !output) throw Error('usage: node split.mjs <pinned Lean source> <existing output directory>');
const src=readFileSync(source,'utf8');
const oid=createHash('sha1').update('blob '+Buffer.byteLength(src)+'\0').update(src).digest('hex');
if(oid!=='bab0846eb695b566f2735faa21fc333cad337241') throw Error('unexpected source blob '+oid);
const modules=split(pruneUnusedResidualRows(src));
for(const [name,contents] of Object.entries(modules)) {
  writeFileSync(join(output,name+'.lean'),contents,{flag:'wx'});
  console.log('STAGED',name,Buffer.byteLength(contents));
}
