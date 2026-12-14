"""Recover the exact input of the isolated rectangular endpoint check.
No full upstream acceptance is inferred. --lean checks it as one new file
against the imported project artifacts, including both statement guards.
"""
from pathlib import Path
import argparse,subprocess,os,tempfile,hashlib,json
d=Path(__file__).resolve().parent
root=d.parent
def source(name):
    for loc in ['current','integration','development']:
        f=root/loc/(name+'.lean')
        if f.exists():return f
    raise FileNotFoundError(name)
def clean(p):
    return ''.join(l for l in p.read_text().splitlines(keepends=True)
                   if not l.startswith(('import ','#print')))+'\n'
def compose():
    pos=next((d/'reductions').glob('*H2.R2.H3.R1.lean'))
    n='OMA.R_'+pos.stem.replace('.','_')
    return (clean(source('StructuredResponse'))+clean(source('RectangularH2'))+
        ''.join((d/'ReviewEndpoint.lean').read_text().splitlines(keepends=True)[1:])+
        clean(pos)+f'\n#oma_guard reduction {n}.main {n.removesuffix("_H3_R1")}.H3 {n}.H1 {n}.H2\n#print axioms {n}.main\n')
def sha(b):return hashlib.sha256(b).hexdigest()
def require(val,msg):
    if not val: raise ValueError(msg)
def verdict(o):
    require(o.count('OMA guard: ok')==2,'Expected two passing guards')
    require(o.count('depends on axioms:')==2,'Missing axiom audit')
    require("'OMA.solution' depends on axioms:" in o,'Wrong theorem')
    require('error:' not in o and 'warning:' not in o,'Diagnostics')
    for rest in o.split('depends on axioms:')[1:]:
        vals=rest.split('[',1)[1].split(']',1)[0].split(',')
        require({s.strip() for s in vals}=={'propext','Classical.choice','Quot.sound'},'Unexpected axioms')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--checkout',type=Path)
    p.add_argument('--lean',type=Path,metavar='BUILD_DIRECTORY')
    a=p.parse_args()
    text=compose()
    report=json.loads((d/'isolated_guard.json').read_bytes())
    require(sha(text.encode())==report['input'],'Changed assembled source')
    for n,h in report['modules'].items():require(sha(source(n).read_bytes())==h,n)
    log=(d/'isolated_guard.log').read_bytes()
    require(sha(log)==report['output'],'Changed log')
    verdict(log.decode())
    if a.checkout:
        subprocess.run(['python3','-B',root/'partial/check.py',a.checkout.resolve()],check=True,stdout=subprocess.DEVNULL)
    if a.lean:
        with tempfile.TemporaryDirectory() as tmp:
            f=Path(tmp)/'EndpointAudit.lean'
            f.write_text(''.join('import '+n+'\n' for n in report['imports'])+text)
            env=dict(os.environ)
            env['LEAN_PATH']=str(a.lean.resolve())+os.pathsep+env.get('LEAN_PATH','')
            cmd=['lean','-j1','-DElab.async=false','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                 '-DwarningAsError=true',str(f)]
            r=subprocess.run(cmd,text=True,capture_output=True,env=env)
            print(r.stdout,r.stderr)
            require(r.returncode==0,'Lean failure')
            verdict(r.stdout)
    print('Isolated target guards and axioms matched. The upstream checker is separate.')
