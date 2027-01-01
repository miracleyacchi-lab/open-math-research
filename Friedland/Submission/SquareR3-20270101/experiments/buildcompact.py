from pathlib import Path
import re
for d in (9,11):
 t=Path('T'+str(d)).read_text()
 def unit(name):
  s=Path(('Compact' if name=='Data' else 'Sparse'+name)+str(d)+'.lean').read_text()
  s=re.sub(r'^(?:import .*|#print .*|set_option \w+ \d+)\n','',s,flags=re.M)
  s=re.sub(r'^(?=theorem |def )','set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n',s,flags=re.M)
  return 'section\n'+s+'\nend\n'
 s=t.replace('__DATA__',''.join(unit(n) for n in ['Data','Checks','Grid']))
 Path('../compact/'+t.splitlines()[0].split('OMAReductions.R_')[1].replace('Arxiv_0805_3777_isGenericRank_of_le_critical_','Arxiv.0805.3777.isGenericRank_of_le_critical.').replace('_R','.R').replace('_H','.H')+'.H'+str((d-3)//2)+'.lean').write_text(s)
