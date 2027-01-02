from pathlib import Path
import json, hashlib, sys
s=Path(__file__).resolve().parent
doc=json.loads((s/'receipt.json').read_text())
rid=doc['reduction']
ns="OMA.R_"+rid.replace('.','_')
parent='OMA.'+(s/'module').read_text().strip().split('.')[1]
guard=(s/'tools/oma_guard.lean').read_text().replace('import Lean\n','',1)
def check(f,main,cmd,target,preflight,stamp):
 raw=(s/f).read_bytes()
 sha=hashlib.sha1(('blob '+str(len(raw))+'\0').encode()+raw).hexdigest()
 assert sha==doc['blobs'][f],(sha,f)
 a,b=raw.decode().split('\n\n',1)
 wrapped=a+'\n\n'+guard+'\n'+b+'\n#oma_guard '+cmd+'\n#print axioms '+target+'\n'
 assert wrapped==(s/(main+'.lean')).read_text(),main
 report=json.loads((s/'local'/(preflight+'.json')).read_text())
 assert report['ok'] and not report['errors'] and report['file']==f
 log=(s/(main+'.log')).read_text()
 assert 'OMA guard: ok' in log and 'sorryAx' not in log and 'error:' not in log
 assert "depends on axioms: [propext, Classical.choice, Quot.sound]" in " ".join(log.split())
 assert (s/(main+'.check')).read_text().strip().endswith('replaying '+stamp)
 print(f,sha,len(raw),'verified with local guard')
red='reductions/'+rid+'.lean'
proof='proofs/'+rid+'.H1.lean'
check(red,'local/Reduce','reduction '+ns+'.main '+parent+'.H2 '+' '.join(ns+'.H'+str(i) for i in range(1,5)),ns+'.main','red','Reduce')
check(proof,'verified/First','proof OMA.solution '+ns+'.H1','OMA.solution','proof','First')
assert (s/red).read_bytes()==(s/('verified/OMAReductions/'+ns.split('.')[1]+'.lean')).read_bytes()
print('Guard inputs are exact. This does not check upstream acceptance.')
