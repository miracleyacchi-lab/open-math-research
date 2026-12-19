from pathlib import Path
import re
here=Path(__file__).resolve().parent
for tag,a,b,c in [('B25_75_155',25,75,155),('B31_93_190',31,93,190),('B47_141_323',47,141,323)]:
 base=(here/f'{tag}.lean').read_text()
 M=(base.split('def literalMask')[1].split(']')[0].split('#[')[1]).split(', ')
 Q=(base.split('def literalTail')[1].split(']')[0].split('#[')[1]).split(', ')
 mask=list(map(int,M)); tail=list(map(int,Q))
 R=(a*b*c+a+b+c-3)//(a+b+c-2)
 sizes=[(i+1)*R//a-i*R//a for i in range(a)]
 def generate(i,j):
  d=sizes[i]+sizes[(i+1)%a]-b
  k=sizes[i]-tail[i]
  tables=[]
  for s in (0,k):
   tab=[0]
   for v in range(s,s+d): tab.append(tab[-1]+int(((mask[i]>>v)&1)==j))
   tables.append(tab)
  return tables
 for j in [0,a//2,a-1]:
  s=(here/f'{tag}Fast{j:02}.lean').read_text().replace('import CenteredPrefixAudit','import CenteredPrefixTableAudit')
  pairs=[('W','gpri',generate((j-2)%a,0)),('Z','gsec',generate((j-3)%a,1))]
  for side,donor,arrs in pairs:
   for i,arr in enumerate(arrs):
    start=f'private def p{side}{i} (u : Nat) : Nat := (#{arr} : Array Nat)[u]!\n'
    k=f'(size ({donor} g)-literalTail ({donor} g))'
    pick='u' if i==0 else f'({k}+u)'
    start+=f'''private theorem p{side}{i}OK : PrefixAudit.prefixTableCheck (fun u => paint ({donor} g) {pick} == g.val) (diff ({donor} g)) p{side}{i} = true := by decide +kernel
'''
    s=s.replace('def wf (',start+'def wf (',1)
  s=s.replace('PrefixAudit.prefixWeight','PrefixAudit.tableWeight')
  s=s.replace('(diff (gpri g)) g.val v.val','(diff (gpri g)) g.val v.val pW0 pW1')
  s=s.replace('(diff (gsec g)) g.val v.val','(diff (gsec g)) g.val v.val pZ0 pZ1')
  s=s.replace('rawWeight_eq_prefixWeight _ _ _ _ _ whd','rawWeight_eq_tableWeight _ _ _ _ _ _ _ whd pW0OK pW1OK')
  s=s.replace('rawWeight_eq_prefixWeight _ _ _ _ _ zhd','rawWeight_eq_tableWeight _ _ _ _ _ _ _ zhd pZ0OK pZ1OK')
  (here/f'{tag}Table{j:02}.lean').write_text(s)
