"""Check the integrity of archived results. Kernel replay is separate."""
import csv,hashlib,re,subprocess,sys,tarfile
from pathlib import Path as P
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pairs(p):
 return {s[66:]:s[:64] for s in p.read_text().splitlines()}
def main():
 base=P(__file__).resolve().parent
 modules=(base/'order.txt').read_text().splitlines()
 assert len(modules)==len(set(modules))==19
 rows=list(csv.DictReader((base/'reference/Root49.tsv').open(),delimiter='\t'))
 assert len(rows)==len(set(x['name'] for x in rows))==6212
 assert sum(int(x['bytes']) for x in rows)==2887479528
 assert all(re.fullmatch(r'[a-f0-9]{64}',x['sha256']) for x in rows)
 objects=pairs(base/'objects.sha256')
 assert set(objects)=={m+'.olean' for m in modules+['Joined1011']}
 proc=subprocess.Popen(['zstd','-dq','-c',str(base/'objects1011.tar.zst')],stdout=subprocess.PIPE)
 seen=set()
 with tarfile.open(fileobj=proc.stdout,mode='r|') as t:
  for f in t:
   assert f.isfile() and f.name in objects and f.name not in seen
   seen.add(f.name)
   assert hashlib.sha256(t.extractfile(f).read()).hexdigest()==objects[f.name]
 proc.stdout.read()
 assert proc.wait()==0 and seen==set(objects)
 for m in modules+['Joined1011']:
  key=m if m!='Joined1011' else 'Join1011'
  code=base/'logic'/(key+'.lean')
  assert not re.search(r'\b(?:axiom|sorry|admit|native_decide|unsafe)\b',re.sub(r'"[^"]*"',"",code.read_text())),key
  p=pairs(base/'records'/(m+'.PASS'))
  assert p[key+'.lean']==digest(code) and p[m+'.olean']==objects[m+'.olean'],m
  log=(base/'records'/((m if m!='Joined1011' else 'join1011')+'.log')).read_text()
  k=(base/'records'/(m+'.kernel')).read_text()
  assert 'replaying '+m in k.splitlines() and not re.search(r'warning:|error:|sorryAx|Lean.ofReduce|Lean.trustCompiler',log+k)
  times=(base/'records'/(m+'.stats')).read_text().splitlines()
  assert len(times)==2 and all(r.split()[2]=='0' for r in times)
 assert p['join1011.log']==digest(base/'records/join1011.log')
 c=pairs(base/'records/Checked1011.PASS')
 assert c['Joined1011.olean']==objects['Joined1011.olean']
 assert c['Joined1011.kernel']==digest(base/'records/Joined1011.kernel')
 assert 'AXIOMS RectangularH3.Unified269.bundle1011' in log
 ax=log.split('AXIOMS RectangularH3.Unified269.bundle1011 #[')[1].split(']')[0]
 assert set(ax.split(', '))=={'propext','Classical.choice','Quot.sound'}
 for name in ['u2Through57','second1011','roof1011','outside1011','medium1011','twoExamples1011','exact1011','official1011','bundle1011']:
  assert re.search(r'KERNEL OK RectangularH3\.[^.]+\.'+name+' :',log),name
 assert 'Iff RectangularH3.H3Exact RectangularH3.Reduction980.left1011' in log
 assert 'Iff RectangularH3.Upper.Ridge.Verified950.H3 RectangularH3.Reduction980.left1011' in log
 assert (base/'records/actual1015.log').read_text().count('kernel_dim=0')==4
 assert subprocess.check_output([sys.executable,str(base/'census.py')])==(base/'records/census.log').read_bytes()
 print('Objects, sources, kernel records, axiom list and arithmetic diagnostics match.')
if __name__=='__main__':main()
