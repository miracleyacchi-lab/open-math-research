from pathlib import Path
import os,json,zipfile,subprocess,hashlib,re
z=zipfile.ZipFile('SquareH2-Recovered.zip')
D=json.loads(z.read('receipts.json'))
C=json.load(open('report.json'))['cases']
B=Path('Restore35.lean').read_text()
results=[]
for j,(key,ps) in enumerate(json.load(open('left.json')).items()):
 parent,n=key.rsplit('.',1)
 stem,=Path('check/reductions').glob('*.R3.'+parent+'.lean')
 mod='R_'+stem.stem.replace('.','_')
 path=Path('proofs')/(stem.stem+'.'+n+'.lean')
 f=Path('check')/path
 seen=set()
 with f.open('wb') as w:
  w.write(f'import OMAReductions.{mod}\nimport Mathlib\n'.encode())
  def visit(k):
   if k in seen:return
   seen.add(k)
   for dep in D[k]['dependencies']:visit(dep)
   b=z.read('proof/'+k+'.lean')
   w.write(b'section\n'+b'\n'.join(l for l in b.split(b'\n') if not l.startswith((b'import ',b'#print',b'#oma_guard')))+b'\nend\n')
  for p in ps:visit(C[p[1:-1].replace(',','_')]['root'])
  body=B.split(f'theorem checked{j} : goal{j} := by')[1].split('#print')[0]
  w.write((B.split('\n',1)[1].split('-- R3')[0]+'end RestoredH2\nopen RestoredH2\n'+f'theorem OMA.solution : OMA.{mod}.{n} := by'+body).encode())
 v=Path(f'verdict{j}.json').resolve()
 r=subprocess.run(['bash','tools/check.sh',str(path),str(v)],cwd='check',env=dict(os.environ,OMA_FC='/tmp/fc',OMA_LINT_MERGED='1',LEAN_NUM_THREADS='1'),capture_output=True)
 q=dict(path=str(path),cases=ps,modules=len(seen),bytes=f.stat().st_size,sha256=hashlib.sha256(f.read_bytes()).hexdigest(),rc=r.returncode,verdict=json.loads(v.read_text()) if v.exists() else None,output=(r.stdout+r.stderr).decode(errors='replace')[:600])
 results.append(q)
 print(j,q['bytes'],str(q['verdict'])[:160],q['output'][:100],flush=True)
 Path('direct-checks.json').write_text(json.dumps(results,indent=2))
 f.unlink()
