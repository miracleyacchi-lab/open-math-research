"""Checked roster comparison. No compilation, solver or independent kernel replay."""
from pathlib import Path
import hashlib,sys,re,json,subprocess as sp
assert __debug__
def digest(path):
 return hashlib.sha256(Path(path).read_bytes()).hexdigest()
stage=sys.argv[1]
assert stage in ('AB','ABC','ABCD')
m=Path(sys.argv[2])
raw=Path('short-wing-paper39/Early30Core.lean')
assert digest(raw)==digest(m/'Early30Core.lean')
roster=[tuple(map(int,z))for z in re.findall(r'\((\d+),(\d+),(\d+)\)',raw.read_text().split('def outstanding :')[1].split(']')[0])]
assert len(roster)==len(set(roster))==59
covered=set(roster[:2])
pins={'Early30Core.lean':digest(raw)}
for label in ('Early33Trim18','Early37Trim14','Early38Trim19'):
 p=m/(label+'.lean')
 assert p.with_suffix('.olean').is_file()
 pin=pins[p.name]=digest(p)
 match=re.search(r'remove32 .+? (\d+) (\d+) (\d+)\n',p.read_text())
 covered.add(tuple(map(int,match.groups())))
assert covered<=set(roster) and len(covered)==5
ranks={}
roots={}
for code in stage:
 rows={}
 for kind in ['Leaves','Grids']:
  name=f'PairWing{kind}{code}39'
  d=Path('checked-'+name)
  sp.run(['sha256sum','--status','-c','SHA256SUMS'],cwd=d,check=True)
  src=d/(name+'.lean')
  log=d/'logs'/(name+'.log')
  receipt=d/'logs'/(name+'.ok')
  assert [digest(src),digest(log)]==[row[:64]for row in receipt.read_text().splitlines()]
  assert all('sorryAx'not in row and 'native'not in row for row in log.read_text().splitlines())
  roots[name]={'manifest':digest(d/'SHA256SUMS'),'source':digest(src),'log':digest(log)}
  if kind=='Leaves':
   assert digest(src)==digest(Path('short-wing-paper39')/src.name)
   rows[kind]=len(re.findall(r'^theorem leaf_',src.read_text(),re.M))
  else:
   endpoints=re.findall(r'^theorem (cell_\d+_\d+_\d+) : GridSpan (\d+) (\d+) (\d+) (\d+) :=',src.read_text(),re.M)
   assert len(endpoints)==src.read_text().count('theorem cell_')
   for theorem,a,b,c,r in endpoints:
    assert theorem==f'cell_{a}_{b}_{c}'
    assert f".Wing{code}.{theorem}' depends on axioms:" in log.read_text()
    x=tuple(map(int,(a,b,c)))
    a,b,c=x
    r=int(r)
    assert r==(a*b*c+a+b+c-3)//(a+b+c-2)
    assert x in roster and x not in ranks
    ranks[x]=(r,code,theorem)
   rows[kind]=len(endpoints)
 assert tuple(rows.values())==dict(A=(181,21),B=(165,19),C=(140,16),D=(30,3))[code]
gain=set(ranks)-covered
rest=set(roster)-covered-set(ranks)
assert len(gain)+len(rest)==54
d=Path('short-terminal-delta-'+stage+'40')
if d.exists():
 sp.run(['sha256sum','--status','-c','SHA256SUMS'],cwd=d,check=True)
else:
 d.mkdir()
 (d/'closed.tsv').write_text('a\tb\tc\tR\tlane\ttheorem\talso_pretrimmed\n'+''.join('\t'.join(map(str,(*x,*ranks[x],int(x in covered))))+'\n'for x in sorted(ranks)))
 (d/'open.tsv').write_text('a\tb\tc\n'+''.join('\t'.join(map(str,x))+'\n'for x in sorted(rest)))
 (d/'INPUT.json').write_text(json.dumps({'exact_source_roster':pins,'checked_terminal_packets':roots},sort_keys=True,indent=2)+'\n')
 (d/'REPLAY.py').write_text(Path(__file__).read_text())
 (d/'LEDGER.md').write_text(f"""# Wing {stage} — checked individual grids

M/Lean: the individual Lean terminals in closed.tsv passed compilation
under the unchanged early-grid definition. The audit prints standard
axioms in the corresponding checked packets. All labels are literal
coordinates, not offsets. The two fields of INPUT.json bind the old
trimmed list and identify every checked source and log.

C: the explicit 59-point Early30Core list includes {len(ranks)} checked
grid calls from this lane; {len(set(ranks)&covered)} overlap the previous
five deletions. The 54-row after19 list therefore loses {len(gain)}
distinct rows and has {len(rest)} outside this union. Run REPLAY.py {stage} /path/to/early/directory
where checked packets and short-wing-paper39 are unpacked together.

O: this table is not itself a Lean proof of a list equivalence. Separate
wrapper modules are needed for the full early wing. No kernel replay or
official checker claim, and no subtraction from a different ledger.
""")
 (d/'SHA256SUMS').write_text(''.join(digest(p)+'  '+p.name+'\n'for p in sorted(d.iterdir())))
 sp.run(['sha256sum','--status','-c','SHA256SUMS'],cwd=d,check=True)
print(d,len(ranks),len(gain),len(rest),digest(d/'SHA256SUMS'))
