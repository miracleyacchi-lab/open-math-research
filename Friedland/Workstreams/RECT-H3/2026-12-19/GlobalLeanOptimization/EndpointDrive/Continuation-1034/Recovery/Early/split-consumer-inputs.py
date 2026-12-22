import csv,re,hashlib,subprocess
from pathlib import Path
r=Path('h3-publish-0453/ThirdClosure'); hist=Path('h3-1012-early')
s=r/'ThirdFiniteAllocationGridResidualNext.lean'
imports=re.findall(r'^import (\w+)$',s.read_text(),re.M)
rows={x['module']: x for x in csv.DictReader((hist/'ORIGINAL-SOURCE-IMPORTS.tsv').open(),delimiter='\t')}
custody={x['module']:x for x in csv.DictReader((hist/'ORIGINAL-OBJECT-CUSTODY.tsv').open(),delimiter='\t')}
split={x['module']: x for x in csv.DictReader((hist/'ALL-ALLOCATION-RECONCILIATION.tsv').open(),delimiter='\t')}
with open('h3-1034-early/SPLIT-CONSUMER-INPUTS.tsv','w') as out:
 w=csv.writer(out,delimiter='\t',lineterminator='\n')
 w.writerow(['module','flat_source_sha256','historical_split_source_sha256','historical_split_olean_sha256','actual_historic_imports','status_no_substitution'])
 for m in imports:
  a=r/'AllocationCustody'/(m+'.lean')
  if not a.exists():a=r/(m+'.lean')
  sh=hashlib.sha256(a.read_bytes()).hexdigest() if a.exists() else ''
  x=rows.get(m,{})
  splitsh=''
  if m in split:
   c=custody[m]
   actual=subprocess.check_output(['tar','-xOf',str(hist/'targeted-archives'/c['archive']),c['member'].removesuffix('.olean')+'.lean'])
   splitsh=hashlib.sha256(actual).hexdigest()
   assert sh!=splitsh
   status='isolated split archive; table and receipt type text agree; full consumer not tested'
  elif m=='ThirdAllocationPacketDispatchNext': status='physical bridge unavailable: imports ThirdGridReceiptBridgeNext'
  elif m=='ThirdAllocA19B0': status='exact split children 0-3 available; top object not found in local archive indexes'
  elif m=='ThirdFiniteOverlapRecovered': status='retain already-accepted canonical choice; not a split candidate'
  else: status='no split main object in isolated custody; frozen flat source fallback'
  w.writerow([m,sh,splitsh,x.get('sha256',''),x.get('historical_source_direct_imports',''),status])
