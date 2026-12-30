#!/usr/bin/env python3
"""Source-only shortest original fixed 4-pair proof: keep EXACT
ComplexAugmented statement/body, actual original X,Y,RX,RY and ownership,
A/B quotient pivots, selected correction inverse and all its checks.

The unused stand-alone sender/receiver radial rank outputs are not needed
by the accepted common-global physical route, whose own true pure radial
coordinate witness is separate. Omit only those independent proof outputs
and their unused sender-only pivot index data. No mathematical input to
ComplexAugmented altered or replaced. No rank calculation or Lean execution.
Run explicit IDs only on parent authorization; do not combine old/new same
FQN provider imports, no overwrite.
"""
from pathlib import Path
import hashlib,json,re,sys
W=Path(__file__).resolve().parent
p=W/'FB-FourPackedInverse-SourceOnly-Ledger.json';assert hashlib.sha256(p.read_bytes()).hexdigest()=='fcb5fb57fa134b7fca0122d01cd8f0d5ed66f95e8804a993cd37d56c793e6e18'
ledger=json.loads(p.read_text());records={v['new']:v for v in ledger['stages']}
ids=list(map(int,sys.argv[1:]));assert ids and set(ids)<=set((0,1,8,9)) and len(set(ids))==len(ids)
out=[]
for z in ids:
 pref=f'FBCertPair{z:02}V2Packed'
 ns=f'RectangularH3.FBOriginalV24.FBCertPair{z:02}V2'
 stages=['Data','Pivots','AnnA','AnnB','Kernels','Rows','ProjV','ProjW','MRef','Entry','Local','']
 prev=None
 for stage in stages:
  old=pref+stage;new=old+'AugOnly';f=W/(old+'.lean')
  raw=f.read_bytes();assert hashlib.sha256(raw).hexdigest()==records[old]['source_sha']
  s=raw.decode();t=s;removed=[]
  if stage=='Data':
   a=t.index('def SNat ');b=t.index('def A0 ',a);removed.append(t[a:b]);t=t[:a]+t[b:]
   a=t.index('def pSVData :');b=t.index('theorem coverA ',a);removed.append(t[a:b]);t=t[:a]+t[b:]
   assert 'theorem coverA ' in t and 'theorem coverB ' in t
  if stage=='Pivots':
   a=t.index('abbrev ISA ');b=t.index('theorem pivotANat ',a);removed.append(t[a:b]);t=t[:a]+t[b:]
   a=t.index('theorem pivotSNat ');b=t.index('end '+ns,a);removed.append(t[a:b]);t=t[:a]+t[b:]
   # Drop inverse import only if its exact provider namespace no longer
   # occurs; the other A/B inverse dependencies stay byte-identical.
   for im in re.findall(r'^import (FBInvPacked\S+)$',t,re.M):
    row=[v for v in ledger['inverse'] if v['new']==im];assert len(row)==1
    if row[0]['ns'] not in t:
     line='import '+im+'\n';t=t.replace(line,'');removed.append(line)
  if stage=='Kernels':
   a=t.index('-- Actual full sender and receiver radial ranks');b=t.index('end '+ns,a)
   removed.append(t[a:b]);t=t[:a]+t[b:]
  if stage=='':
   a=t.index('def Sint ');b=t.index('theorem Amod ',a);removed.append(t[a:b]);t=t[:a]+t[b:]
   for nm in ['senderRadialComplex','receiverRadialComplex']:
    line='#print axioms '+nm+'\n';assert line in t;t=t.replace(line,'');removed.append(line)
   # Check statement and proof of actual needed output precisely unchanged.
   orig=s[s.index('theorem ComplexAugmented '):s.index('#print axioms actual_ownership')]
   curr=t[t.index('theorem ComplexAugmented '):t.index('#print axioms actual_ownership')]
   assert orig==curr
  if prev is not None:
   a='import '+prev+'\n';assert t.count(a)==1;t=t.replace(a,'import '+prev+'AugOnly\n')
  assert all(x not in t for x in ('senderRadialMod','receiverRadialMod','senderRadialComplex','receiverRadialComplex','ISinverse','pivotSNat','pivotS'))
  f=W/(new+'.lean');assert not f.exists();f.write_text(t)
  checks=re.findall(r'^(?:theorem|def|abbrev) ([^\s:]+)',t,re.M)
  # Separate exact type+axiom audit for literal theorem outputs. Data
  # definitions only also have exact type audit; select all public decls
  # if no theorem. No unnecessary evaluation of original matrix entries.
  th=re.findall(r'^theorem ([^\s:]+)',t,re.M) or checks
  au=W/(new+'Type.lean');assert not au.exists()
  au.write_text('import '+new+'\n'+''.join('#check @'+ns+'.'+a+'\n#print axioms '+ns+'.'+a+'\n' for a in th))
  out.append({'pair':z,'prior':old,'prior_sha':hashlib.sha256(raw).hexdigest(),'module':new,'source_sha':hashlib.sha256(f.read_bytes()).hexdigest(),'type_sha':hashlib.sha256(au.read_bytes()).hexdigest(),'removed_unused_blocks_sha':[hashlib.sha256(x.encode()).hexdigest() for x in removed],'imports':re.findall(r'^import (\S+)',t,re.M)})
  prev=old
 # Exact full local template consumer import only (no theorem edits).
 nam=f'FBV4Pair{z:02}PackedLocalBridge2039';p0=W/(nam+'.lean');s=p0.read_text()
 assert 'import '+pref+'\n' in s
 t=s.replace('import '+pref+'\n','import '+pref+'AugOnly\n')
 p1=W/(nam+'AugOnly.lean');assert not p1.exists();p1.write_text(t)
 out.append({'pair':z,'module':p1.stem,'prior':nam,'prior_sha':hashlib.sha256(p0.read_bytes()).hexdigest(),'source_sha':hashlib.sha256(p1.read_bytes()).hexdigest(),'imports':re.findall(r'^import (\S+)',t,re.M)})
f=W/('FB-MinimalAugOnly-SourceOnly-'+''.join(f'{z:02}' for z in ids)+'.json');assert not f.exists();f.write_text(json.dumps(out,indent=2)+'\n')
print(f.name,hashlib.sha256(f.read_bytes()).hexdigest(),len(out))
