#!/usr/bin/env python3
"""Exact arithmetic intersection with the checked Wave45 finite-delta gate."""
import argparse,csv,re,hashlib,json
from pathlib import Path
from count import interval, summary, digest
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('roster',type=Path,help='m54residual packet directory')
p.add_argument('compiled',type=Path,help='Wave45/DensityTwo/compiled42-fee')
p.add_argument('fleet',type=Path,help='Wave43 compiled41-fleet with WideFleet40')
a=p.parse_args()
def check(path, names):
 ref={name:key for key,name in (l.split('  ',1)for l in (path/'SHA256SUMS').read_text().splitlines())}
 for n in names:
  assert (path/n).resolve().is_relative_to(path.resolve())
  assert digest(path/n)==ref[n],n
 return {n:ref[n]for n in names}
pins={}
pins.update(check(a.roster,['Reports/MASKS.tsv','Reports/SUMMARY.json','count.log']))
pins.update(check(a.compiled,['WideFleetFree41.lean','WideFleetFree41.log','EchoForestBill40.lean']))
pins.update(check(a.fleet,['WideFleet40.lean','WideFleet40.log']))
fl=(a.fleet/'WideFleet40.log').read_text()
assert re.search(r'^exit 0 seconds',fl,re.M) and 'sorryAx' not in fl and 'error:' not in fl
g=(a.fleet/'WideFleet40.lean').read_text()
for name,j,l,hs in [('first',1,7,2),('fleet',2,26,5)]:
 assert f"Fleet.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in fl
 s=g.split(f'theorem {name} (H : Strict (s+2) b c) (ha : {hs}≤s)',1)[1].split('GridSpan',1)[0]
 assert '(hd : 2≤δ)' in s and f'(lo : {l}≤h) (price : δ*h≤b+s)' in s
 assert f'(room : c≤c/{l}*h) (cap : c≤(expected (s+2) b c-'+('c'if j==1 else '2*c')+')*h)' in s
 assert '(he : deficit (s+2) b c='+('b+s'if j==1 else '2*(b+s)')+'+δ)' in s
log=(a.compiled/'WideFleetFree41.log').read_text()
assert re.search(r'^exit 0 seconds',log,re.M) and 'sorryAx' not in log and 'error:' not in log
assert "Fleet.Plain.charged_grid' depends on axioms: [propext, Classical.choice, Quot.sound]" in log
assert 'def toll (a j b δ : ℕ) := j*j-(a*(j*b-δ))%(j*j)' in (a.compiled/'EchoForestBill40.lean').read_text()
assert 'theorem charged_grid (H : Strict (s+2) b c) (hs : 11≤s)' in (a.compiled/'WideFleetFree41.lean').read_text()
assert '(he : deficit (s+2) b c=2*(b+s)+δ) (hd : 1≤δ) (hu : δ≤2*s+10 ∨ 2*((b+s)%δ)≤2*s+4+δ)' in (a.compiled/'WideFleetFree41.lean').read_text()
assert '(fee : (s+2)*δ*(2*s+δ)<Invoice.toll (s+2) 2 b δ*(2*(b+s)+δ))' in (a.compiled/'WideFleetFree41.lean').read_text()
roster=set();hits=set()
with (a.roster/'Reports/MASKS.tsv').open()as f:
 for x in csv.DictReader(f,delimiter='\t'):
  A,b,m,n=map(int,(x['a'],x['b'],x['deficit_mask'],x['keys']))
  assert m.bit_count()==n
  s=A-2;L=b+s
  assert s>=11 and b>=A
  for E in range(m.bit_length()):
   if m>>E&1==0:continue
   k=A,b,E
   assert k not in roster
   roster.add(k)
   delta=E-2*L
   if delta<1:continue
   toll=4-(A*max(0,2*b-delta))%4 # Nat subtraction
   if (delta<=2*s+10 or 2*(L%delta)<=2*s+4+delta) and A*delta*(2*s+delta)<toll*(2*L+delta):
    hits.add(k)
assert summary(roster)==tuple(json.loads((a.roster/'Reports/SUMMARY.json').read_text())['left'])
fully=set(hits)
covered=sum(interval(k)[1]-interval(k)[0]+1 for k in hits)
partial=[]
cut=[]
for key in sorted(roster-hits):
 A,b,E=key
 L=A+b-2
 lo,hi,R=interval(key)
 last=lo-1
 for j,l in ((1,7),(2,26)):
  d=E-j*L
  if d<2:continue
  h=L//d
  if h<l:continue
  v=min(hi,R*h//(1+j*h))
  c=min(v,v//l*h)
  if c<lo:continue
  # Exact replay of the published source hypotheses at this endpoint.
  assert A>=j+3 and b>=A and lo<=c<=hi and c<(A-1)*(b-1)
  assert d*h<=L and c<=c//l*h and c<=max(0,R-j*c)*h
  assert (R-1)*L<(E+1)*c and E*c<=R*L
  if c>last:
   last=c; method=(j,h)
 if last<lo:continue
 covered+=last-lo+1
 j,h=method
 cut.append(dict(zip(('a','b','E','lo','hi','R','paid_to','j','h'),key+(lo,hi,R,last,j,h))))
 if last==hi:fully.add(key)
 else:partial.append(key)
result={'predicates':'C application of previously checked WideFleet40 first/fleet and WideFleetFree41 charged_grid; no new Lean theorem',
        'sha256':pins,'before':summary(roster),'plain_fully':summary(hits),
        'combined_fully':summary(fully),'total_already_covered_triples':covered,'partially_closed_keys':len(partial),
        'after':(len(roster-fully),summary(roster)[1]-covered),'plain_keys':[],'bounded_charts':cut}
for k in sorted(hits):
 lo,hi,R=interval(k)
 result['plain_keys'].append(dict(zip(('a','b','E','lo','hi','R'),k+(lo,hi,R))))
assert __debug__
print(json.dumps(result,indent=2))
