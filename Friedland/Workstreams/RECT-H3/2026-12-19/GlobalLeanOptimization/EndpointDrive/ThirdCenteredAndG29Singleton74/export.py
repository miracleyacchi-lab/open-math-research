import csv, runpy, sys
from pathlib import Path
p=Path(sys.argv[1]); d=Path('/tmp/h3-conn/src')
ub=p/'LeanWave109/ThirdGapUnified/census.py'; orig=p/'LeanWave107/Intervals/Endpoints/ThirdSegments107.lean'; extra=p/'LeanWave108Links/ThirdGapSupplement/src/ThirdSupplement108.lean'
sys.argv=[str(ub),str(orig),str(extra)]
ctx=runpy.run_path(str(ub))
ns=ctx['negative'];base=ctx['checked']
t=p/'LeanWave110/ThirdGapWingAOP/TARGETS.tsv'
wing={(int(row['a']),int(row['b'])) for row in csv.DictReader(t.open(),delimiter='\t')}
assert len(wing)==125 and wing<=ns.keys()-base
remaining=sorted(ns.keys()-base-wing);assert len(remaining)==387
assert {ab for ab in remaining if 13<=ab[0]<=24 and ab[1]<=64}=={(13,27),(14,49),(15,31),(18,37)}
with open('/tmp/h3-negative-next/FINITE-NEGATIVE-387.tsv','w') as f:
 f.write('a\tb\tc\tR\ts\tstrictCap\n')
 for a,b in remaining:
  c,rank,s=ns[a,b]
  strict_cap = c+1 < (a-1)*(b-1) and rank != ctx['expected'](a,b,c+1)
  assert strict_cap
  f.write(f'{a}\t{b}\t{c}\t{rank}\t{s}\t{int(strict_cap)}\n')
def mask(xs,a):return hex(sum(1<<b for aa,b in xs if aa==a))
vec=lambda a:'#[\n  '+',\n  '.join(a)+']'
(d/'ThirdNegativeArithmeticData.lean').write_text(f'''import Mathlib.Data.Nat.Bits
namespace RectangularH3.ThirdNegativeArithmetic

def unifiedMasks : Array Nat := {vec(mask(base,a) for a in range(116))}
def wingMasks : Array Nat := {vec(mask(wing,a) for a in range(116))}
def remainingMasks : Array Nat := {vec(mask(remaining,a) for a in range(116))}

end RectangularH3.ThirdNegativeArithmetic
''')
