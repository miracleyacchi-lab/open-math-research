from pathlib import Path
import hashlib,sys
B=Path(sys.argv[1]); A=Path(sys.argv[2]); D=Path(sys.argv[3])
base=list(map(Path,(A/'ACTIVE-LEAN-PATH').read_text().strip().split(':')))
extra=[B/p for p in ('h3-case3a-0925.v4sntP/obj','h3-spine-2247/obj','h3-shared-spine-arithmetic/obj','h3-centered-width-recovery/reduced-rank-budget-I/obj','h3-complex-instance-native/obj')]
def select(ds):
 res={}
 for d in ds:
  if not d.is_dir(): raise SystemExit(f'missing overlay {d}')
  for f in sorted(d.glob('*.olean')): res.setdefault(f.name,f)
 return res
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
bm,em=select(base),select(extra)
inter=set(bm)&set(em)
if inter: raise SystemExit(f'shadow audit must be extended for {sorted(inter)}')
active=select(base+extra)
pins={
'OfficialAfterThirdWingA17FifthD9Transferred1031.olean':'cd9ac3204c55ae2c6b2e11f17757cc56547fb45d53237b70bfea7828c10a8da7',
'OfficialAfterA17FourthAndCase3aD91031.olean':'a948c3879a64cd817240735d874360582e3dc8811517289276a35407417812e3',
'SixOneD1Balanced.olean':'4b928ca36926418077ffec038844b2e31fa5d738f1e7736e24b71c7f806aa2c7',
'SixOneOddBudgetD1.olean':'09a7712efbf7c1cc7a49d35bfd492cfa7d36a7f146c0007aa1d76208bb3d886c',
'Case3aValidMinimum0925.olean':'06a18e93dfbb52562bcdc5b7a3848d228f820388770c5e4d5b83af3d51155e16',
'Case3aLocalStandardMinimum0925.olean':'7bd6fec50c08529651b7a923fda2a6306bdd3cfbd2c34b337a1dbec1f39cab46',
'Case3aLocalAbstract0848.olean':'0789e0059e023d5f31bde7fcb4406de78ac2baa2121388be24336c71c17d7552',
'Case3aComplexFtaMinimum0925.olean':'93a9972cb9dcc2318e67c32f1a6df893ad1938cbc3653584b6587af0c024f62f',
'ThirdOfficialAfterRestored387Ends.olean':'4a0c2ec64ad4a464ba0fad15cccf89b6825e1ca3046ed1d32888ac9ba2fb7fcc',
'SharedSpineCase3aFinalActual.olean':'b544a3ae06e8ac1021379df7b2d6d83ac51b83cf36a17c82c400f3f3248df196',
}
for n,h in pins.items():
 p=active[n]
 if sha(p)!=h: raise SystemExit(f'active object pin mismatch {n}: {p} {sha(p)}')
 print(n, h, p, sep='\t')
print(f'{len(bm)} accepted first-hit names; {len(em)} append-only names; {len(inter)} inter-side shadow names')
(D/'ACTIVE-LEAN-PATH').write_text(':'.join(map(str,base+extra))+'\n')
