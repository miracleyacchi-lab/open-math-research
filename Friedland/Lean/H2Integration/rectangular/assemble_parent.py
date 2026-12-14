"""Make a single rectangular H2 draft and run upstream lint in a clean copy.
This draft is not an accepted submission. The main build uses the dependency
graph and is distinct from checking this transformed file under the real imports.
"""
import argparse,hashlib,json,re,shutil,subprocess,tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
TARGET='Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H2'
PARENT='OMA.R_'+TARGET[:-3].replace('.','_')
def sha(b):
    return hashlib.sha256(b).hexdigest()
def blob(b):
    return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def sources(work):
    result={}
    def read(m):
        if m in result or m=='UpBoth' or m.startswith('Mathlib'): return
        p=work/(m+'.lean')
        if not p.exists() and m in ('StructuredResponse','RectangularH2'):
            p=BASE/'development'/p.name
        s=p.read_text()
        if m=='BothReductions':
            s=(BASE/'partial/reductions'/(TARGET+'.R2.lean')).read_text()
        for l in s.splitlines():
            if l.startswith('import '):
                name=l.split()[1]
                if not name.startswith('OMAReductions.'):read(name)
        result[m]=s
    read('RectangularH2')
    return result
def clean(s):
 # Retain scoped settings, and scope global limits to the next individual declarations.
 s=re.sub(r'/-.*?-/','',s,flags=re.S)
 s=re.sub(r'--[^\n]*','',s)
 lines=[];opt={};names={};inOpt=False
 for l in s.splitlines():
  l=l.rstrip()
  if not l or l.startswith(('import ','#print ','#check ')):continue
  if l.startswith('local notation '):
   t,r=re.fullmatch(r'local notation "(.+?)" => (.*)',l).groups()
   for k,v in names.items():r=re.sub(r'(?<![.\w])'+k+r'(?![\w\x27])',lambda _:v,r)
   names[t]='('+r+')'
   continue
  if l.startswith('end') or l.startswith('namespace '):names={}
  if l.startswith('set_option '):
   if not l.endswith(' in'):
    _,k,v=l.split()[:3]
    opt[k]=v
    continue
   inOpt=True
  elif re.match(r'^(?:(?:noncomputable|private|protected) )*(?:theorem|lemma|def|abbrev|instance) ',l):
   if not inOpt:
    lines.extend('set_option '+k+' '+v+' in' for k,v in opt.items())
   inOpt=False
  for k,v in names.items():
   l=re.sub(r'(?<![.\w])'+k+r'(?![\w\x27])',lambda _:v,l)
  lines.append(l)
 return '\n'.join(lines)+'\n'

def make(work,dest,up):
    contents=sources(work)
    s='import '+PARENT.replace('OMA.','OMAReductions.')+'\nimport Mathlib\n\n'
    for m,v in contents.items():
        s+='\nsection\n'+clean(v)+'end\n'
    s+='\ntheorem OMA.solution : '+PARENT+'.H2 :=\n  ResearchVerification.Friedland.RectH2.CommonFloor.rectangular_h2\n'
    sub='proofs/'+TARGET+'.lean'
    (dest/'proofs').mkdir(exist_ok=True,parents=True)
    (dest/sub).write_text(s)
    info=json.loads((BASE/'partial/evidence/manifest.json').read_text())
    report={'target':TARGET,'sha256':sha(s.encode()),'bytes':len(s.encode()),
        'sources':{k:sha(v.encode()) for k,v in contents.items()},
        'parent_import':PARENT.replace('OMA.','OMAReductions.'),'upstream':info['upstream']}
    if up:
        with tempfile.TemporaryDirectory() as tmp:
            stage=Path(tmp)
            for f,h in info['official_inputs'].items():
                b=(up/f).read_bytes()
                if blob(b)!=h:raise ValueError('Different input '+str(f))
                (stage/f).parent.mkdir(exist_ok=True,parents=True)
                (stage/f).write_bytes(b)
            for extra in ('tools/large_proofs.txt',):
                if (up/extra).is_file():
                    shutil.copyfile(up/extra,stage/extra)
            (stage/'proofs').mkdir(exist_ok=True)
            shutil.copyfile(dest/sub,stage/sub)
            result=subprocess.run(['bash','tools/check.sh',sub,'result.json','--batch-lint-only'],cwd=stage)
            verdict=json.loads((stage/'result.json').read_text())
            report['lint']={'exit':result.returncode,'ok':verdict['ok'],'errors':verdict['errors']}
    (dest/'rectangular_parent.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
    print(sub,report['bytes'],report.get('lint'))
    return 0 if report.get('lint',{}).get('ok',True) else 1
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('dest',type=Path)
    p.add_argument('--upstream',type=Path)
    a=p.parse_args()
    raise SystemExit(make(a.work,a.dest,a.upstream))
