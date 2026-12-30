/*
Original V24 h=2, s≠2 native nonnegative physical flow and packet plans,
no assumption that old fixed-shift Two38 geometry covers these.
Reuse exact source-side §7.34 planner, do not rerun settled h2/s2 list.
*/
const fs=require('fs'),path=require('path'),dir=__dirname;
const src=fs.readFileSync(path.join(dir,'Flow38VariablePackets.js'),'utf8');
const {coverage}=new Function(src.slice(src.indexOf('const memo='),src.indexOf('let rows=[]'))+';return {coverage};')();
let D=fs.readFileSync(path.join(dir,'FA-Hall738-paper-candidates.tsv'),'utf8').trim().split('\n').slice(1).map(l=>JSON.parse(l.split('\t').at(-1))).filter(p=>p.h===2&&p.s!==2&&p.nativeCells);
let rows=[],left=[],oldSizeCount=0,stageGood=0,retimed=0;
for(let p of D){
 const{a,b,c,r,s,M,d,S,Z,ell}=p,idx=i=>(i%a+a)%a;
 let pref=[],cur=0;for(let i=0;i<a;i++){cur+=S[i]-Z[idx(i+s)];pref.push(cur)}
 if(cur)throw Error('total');
 const lo=-Math.min(0,...pref),hi=Math.min(...pref.map((x,i)=>S[i]-x));
 if(lo>hi)throw Error('paper Hall no balance');
 if(M.every((x,i)=>x>=3*d[i]+2)&&d.every((x,i)=>2*x+1<=ell[idx(i+s)]&&2*x+1<=ell[idx(i+s+1)]))oldSizeCount++;
 let tab=M.map((x,i)=>coverage(x,d[i],ell[idx(i+s)],ell[idx(i+s+1)]));
 let chosen=null;for(let H=lo;H<=hi;H++)if(M.every((_,i)=>tab[i][pref[i]+H]!==null)){chosen=H;break}
 if(chosen===null){left.push([a,b,c,r,s]);continue}
 if(chosen===lo)stageGood++;else retimed++;
 let pieces=M.map((x,i)=>({owner:i,M:x,d:d[i],lA:ell[idx(i+s)],lB:ell[idx(i+s+1)],destA:idx(i+s),destB:idx(i+s+1),y:pref[i]+chosen,...tab[i][pref[i]+chosen]}));
 // Independent exact flow from source row sums and destination shifts.
 let y=pieces.map(x=>x.y);
 if(y.some((x,i)=>x+Z[idx(i+s)]!==y[idx(i-1)]+S[i]||x<0||x>S[i]))throw Error('balance');
 rows.push([a,b,c,r,s,chosen,JSON.stringify(pieces)].join('\t'));
}
fs.writeFileSync(path.join(dir,'FA-HallTwo-other-shifts-packets.tsv'),'a\tb\tc\tr\ts\tH\townerPlans\n'+rows.join('\n')+'\n');
fs.writeFileSync(path.join(dir,'FA-HallTwo-other-shifts-left.json'),JSON.stringify(left));
console.log(JSON.stringify({n:D.length,positive:rows.length,left:left.length,leastStage:stageGood,retimed,oldSizeAndSeats:oldSizeCount},null,2));
