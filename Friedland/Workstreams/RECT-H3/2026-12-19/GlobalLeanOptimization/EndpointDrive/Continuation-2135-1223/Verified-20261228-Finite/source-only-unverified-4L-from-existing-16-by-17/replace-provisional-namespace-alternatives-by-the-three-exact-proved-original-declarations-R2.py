from pathlib import Path
import re,hashlib,json
D=Path(__file__).resolve().parent;rows=json.loads((D/'observed-original-declaration-type-expressions-not-a-kernel-check-dec28.json').read_bytes());expected={'H3Forward16_17_37_148_5_20.physical':['FACombo.Part',16,17,148,20,15],'H3Forward16_17_37_148_6_24.physical':['FACombo.Part',16,17,148,24,18],'FACombo.grid_16_17_37_148':['RectangularH3.GridSpan',16,17,37,148]}
for m,j in rows.items():
 t=j['type_syntax'];act=[t[0]]
 for arg in t[1:]:
  _,n=arg[2];assert arg==['OfNat.ofNat','Nat',['nat',n],['instOfNatNat',['nat',n]]];act.append(n)
 assert act==expected[m]
ori=next(D.glob('TwoExisting*.lean'));s=ori.read_text();s=re.sub(r'\(by first \| exact _root_\.(H3Forward16_17_37_148_[56]_\d+\.physical).*?\)',r'_root_.\1',s);assert s.count('_root_.H3Forward16_17_37_148')==2 and 'by first'not in s
f=D/'ExactOriginalSixAndFiveHeight16By17GaleBlocksPayTheEntireFourSeamFiniteAndInfiniteRegionIfTheUncachedPhysicalAxisExtensionIsCheckedDec28.lean';f.write_text(s);ds=D/'selected-original-fa148-raw-two-seeds-and-single-conclusion-exact-probe.lean';ds.write_text('import H3More\nexample : FACombo.Part 16 17 148 20 15 := H3Forward16_17_37_148_5_20.physical\nexample : FACombo.Part 16 17 148 24 18 := H3Forward16_17_37_148_6_24.physical\nexample : RectangularH3.GridSpan 16 17 37 148 := FACombo.grid_16_17_37_148\n');print(hashlib.sha256(s.encode()).hexdigest())
