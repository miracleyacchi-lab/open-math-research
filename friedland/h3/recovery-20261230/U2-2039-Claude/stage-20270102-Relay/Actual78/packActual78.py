from pathlib import Path as P
import re,hashlib,zipfile,csv,sys
files=[P(s) for s in """verifyActual78.sh packActual78.py RESULT_Actual78.ja.md
WORK78 FAB78 finite79.py added79.csv runnerExtra78.log runnerEdge78.log runnerLast79.log find78.py finite78.py runner78 runner78.log added78.csv
build78.py Cases78.csv scan78.cpp LargeBox78.csv fabproof/ReadBoxes78.lean
runboxes78 readAll78.log""".split()]
rows=list(csv.DictReader(open('added79.csv')))
work=[]
for h in rows:
 k='_'.join(h[t] for t in 'abc')
 binary=P('seeds/'+k).is_file()
 seed=P('seeds' if binary else 'doubleSeeds')/k
 names=P('singleSeeds' if binary else 'doubleSeeds')/(k+'.list')
 work+=names.read_text().split()
 files.extend([seed,names])
nmat=len(work)
def rec(n):
 if n in work:return
 p=P('work')/(n+'.lean')
 for x in re.findall(r'^import (U2\w+(?:7[89]|8[01]))$',p.read_text(),re.M):
  if x not in ['U2Split178','U2Split180','U2Joint80','U2Move81']:rec(x)
 work.append(n)
rec('U2Final81')
fab="PlaneGap78 SmallGap78 GapChecker78 BoxVerify78 Cases78 Thin78 Union78 NewFirst78 Tables78 Frontier78 Scope78 Tables79 Frontier79 Scope79 Scope80 Scope81".split()
print('Geometry',len(work)-nmat,'finite certificates',nmat,'fabproof',len(fab))
reports=0
for folder,names,order in [('work',work,'WORK78'),('fabproof',fab,'FAB78')]:
 P(order).write_text(''.join(x+'\n' for x in names))
 for m in names:
  p=P(folder)/m
  for e in ['lean','olean','check','log']:files.append(p.with_suffix('.'+e))
  s=p.with_suffix('.lean').read_text()
  assert not re.search(r'(^|\s)(sorry|admit|axiom|native_decide|implemented_by|unsafe|sorryAx)(\s|$)',s),m
  ch=p.with_suffix('.check').read_text().strip()
  assert ch.endswith('replaying '+m) and not re.search('error|failed',ch,re.I),m
  log=p.with_suffix('.log').read_text()
  assert not re.search('error:|warning:|sorryAx',log),m
  ax=re.findall(r'depends on axioms:\s*\[(.*?)\]',log,re.S)
  assert ax,m
  for item in ax:
   assert {x.strip() for x in item.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'},(m,item)
  reports+=len(ax)
print(len(work)+len(fab),'modules,',reports,'axiom reports')
assert len(files)==len(set(files))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
if 'count' in sys.argv:sys.exit(0)
assert len(rows)==14
assert digest(P('LargeBox78.csv'))=='a7e5909af5c2f4749021683a6116d7a73e15cc81e9b484f2155682a08abc9b36'
for full in (False,True):
 name=P('U2_Actual78.zip' if full else 'SourceActual78.zip')
 selected=[f for f in files if full or (f.suffix!='.olean' and f.name!='LargeBox78.csv')]
 with zipfile.ZipFile(name,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
  for p in selected:z.write(p)
  z.writestr('SHA256_ACTUAL78' if full else 'SHA256_SOURCE_ACTUAL78',''.join(digest(p)+'  '+str(p)+'\n' for p in selected))
 with zipfile.ZipFile(name) as z:assert z.testzip() is None
 print(name,len(selected),name.stat().st_size,digest(name))




