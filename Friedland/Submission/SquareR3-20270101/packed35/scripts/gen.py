from pathlib import Path
import json,re
key,ps=next((k,p) for k,p in json.load(open('../left.json')).items() if len(p)>1)
f,=Path('reductions').glob('*.R3.'+key[:-3]+'.lean')
s=f.read_text()
template=s.split('def H3 : Prop :=')[1].split('theorem main')[0].strip()
def emit(parent,n,groups):
 stem=parent+'.'+n+'.R1'
 target='OMA.R_'+parent.replace('.','_')
 ns='OMA.R_'+stem.replace('.','_')
 code='import OMAReductions.'+target[4:]+'\nimport Mathlib\n\nopen scoped Nat BigOperators\nnamespace '+ns+'\n\n'
 for i,g in enumerate(groups,1):
  code+=f'def H{i} : Prop :=\n  '+re.sub(r'\[\(.*?\)\]', '['+', '.join(g)+']', template)+'\n\n'
 ls=sum(groups,[])
 code+='theorem main : '+''.join('H%d → '%i for i in range(1,len(groups)+1))+target+'.'+n+' := by\n  intro '+ ' '.join('h%d'%i for i in range(1,len(groups)+1))+' i j h\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at h\n  rcases h with '+' | '.join(['h']*len(ls))+'\n'
 for i,g in enumerate(groups,1):code+=f'  · exact h{i} i j (by rw [h]; decide)\n'*len(g)
 code+='\nend '+ns+'\n'
 Path('reductions/'+stem+'.lean').write_text(code)
 print('reductions/'+stem+'.lean')
 return stem
gs=[ps[:3],ps[3:7],ps[7:11],ps[11:]]
root=emit(f.stem,'H3',gs)
for i,g in enumerate(gs,1):emit(root,'H%d'%i,[[p] for p in g])
