"""Repeat the fixed scalar tests solely to extract the exact live seam."""
import csv, hashlib, io, pathlib, subprocess
p=pathlib.Path(__file__).parent
prefix=(p/'a5-gates.js').read_text().split('const counts=[0,0,0,0]')[0]
data=subprocess.check_output(['node','-'],input=(prefix+"""
let prior=[0,0,0,0], live=[0,0,0,0];
for (let b=41;b<2600;b++) for (let t=1;2*t<b+3;t++){
 const z=parameters(b,t); if(!z)continue;
 const mode=z.old?0:mixed(z)?1:repeated(z)?2:3;
 (t<=4?prior:live)[mode]++;
 if(mode===3)console.log([5,b,b+3+t,z.R,z.E,t].join('\t'));
}
console.log(JSON.stringify({prior,live}));
""").encode()).decode().splitlines()
print(data[-1])
rows=[tuple(map(int,row.split())) for row in data[:-1]]
covered,live=[row for row in rows if row[-1]<=4],[row for row in rows if row[-1]>=5]
def end(rows): return {(a,b,R): (a,b,c,R,E) for a,b,c,R,E,t in rows}
assert len(rows)==32 and len(end(rows))==29
with (p/'a5-ranks.tsv').open() as f:
    table=[tuple(map(int,z)) for z in list(csv.reader(f,delimiter='\t'))[1:]]
assert list(end(rows).values())==table
assert set(end(covered)).isdisjoint(end(live))
assert all(E==a*b-R and 0<E-(a+b-2)<a+b-2 for a,b,c,R,E in end(live).values())
assert len(covered)==3 and len(live)==29 and len(end(live))==26
print('early endpoints',list(end(covered).values()))
s='a\tb\tc\tR\tE\n'+''.join('\t'.join(map(str,z))+'\n' for z in end(live).values())
(p/'live-a5.tsv').write_text(s)
print('live 26 chain endpoints sha256',hashlib.sha256(s.encode()).hexdigest())
print('live compressed columns',sum(c*(E-a-b+2) for a,b,c,R,E in end(live).values()))
