"""Match the generated sources against the checked modules and audit
recorded axiom sets. This does not run Lean. Use verify.py for a fresh replay.
"""
from pathlib import Path
from hashlib import sha256
import json,subprocess,sys
here=Path(__file__).resolve().parent
work=Path(sys.argv[1])
doc=json.loads((here/'checked.json').read_text())
mods=doc['modules']
logs=0
for name,meta in mods.items():
    file=work/(name+'.lean')
    if sha256(file.read_bytes()).hexdigest()!=meta['source_sha256']:
        raise SystemExit('Source changed: '+name)
    if not meta['lean']:raise SystemExit('Failed entry in successful set: '+name)
    if 'axiom_log' in meta:
        subprocess.run([sys.executable,'-B',str(here.parents[1]/'audit.py'),str(file),
                          str(here/meta['axiom_log'])],check=True)
        logs+=1
    elif '#print axioms ' in file.read_text():
        raise SystemExit('Missing axiom log: '+name)
print('Matched',len(mods),'source hashes and',logs,'axiom logs.',
      sum(m['leanchecker'] for m in mods.values()),'separate successful kernel replays recorded.')
