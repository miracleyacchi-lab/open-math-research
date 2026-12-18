"""Replay the audited modules with the previous proof modules on LEAN_PATH."""
from pathlib import Path
from os import environ
from subprocess import run
import re
proof=Path(__file__).resolve().parents[1]/"Proof"
env=dict(environ)
env['LEAN_PATH']=str(proof)+(':'+env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
pending={f.stem:f for f in proof.glob('*.lean')}
while pending:
    ready=[(m,f) for m,f in pending.items() if not (
        set(re.findall(r'^import\s+(\S+)',f.read_text(),re.M)) & set(pending))]
    if not ready:
        raise RuntimeError('Circular local imports')
    for m,f in sorted(ready):
        run(['lean','-j1','-M3350','-DwarningAsError=true','-o',m+'.olean',f.name],
            check=True,cwd=proof,env=env)
        run(['leanchecker','-v',m],check=True,cwd=proof,env=env)
        del pending[m]
