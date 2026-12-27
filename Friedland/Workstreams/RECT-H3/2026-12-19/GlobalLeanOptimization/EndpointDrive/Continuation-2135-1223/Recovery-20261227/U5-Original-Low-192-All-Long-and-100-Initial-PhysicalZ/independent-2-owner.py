from pathlib import Path as P
import hashlib
w=P(__file__).resolve().parent; orig=w.parent/'source38/PaperPackage38';sel='U5Original25CacheLowDegreePhaseAndPhysicalFrameOnActual395Dec27'
m='U5Low192Low28TwoSourceSameDec27';q=w/(m+'.lean');p=orig/'Low28Two.lean';assert not (w/(m+'.olean')).exists();strip=lambda s:'\n'.join(a for a in s.splitlines() if not a.startswith('import ')).strip();assert strip(q.read_text())==strip(p.read_text());q.write_text('import '+sel+'\n'+strip(p.read_text())+'\n')
q=w/'U5AllBeyondTwelveLowWidth192AtTheActualCriticalGridDec27.lean';p=orig/'Low28Wide.lean';s=p.read_text().replace('import Low28Port','import U5Low192Low28PairSourceSameDec27\nimport SlimFifthDegree13ArithmeticDec27').replace('import Phase28','import '+sel);s=s[:s.index('theorem lowWideGrid28 ')]+'''theorem lowWideLongGridAtActual192Dec27 (ha : 13≤a) (ua : a≤24) (hb : 192≤b)
  (lo : L a b+13≤c) (small : 2*(expected a b c/a)-b<14)
  (e : 3*b<deficit a b c) : GridSpan a b c (expected a b c) := by
 rcases lowWide28 ha ua hb lo small with v|v
 · exact pairGrid28 v
 exact H3Split28.grid v e
#print axioms lowWideLongGridAtActual192Dec27
end RectangularH3.V24Central
''';q.write_text(s)
p=(orig/'Low28Wide.lean').read_text();s=p[p.index('theorem lowWideGrid28 '):];hdr='import U5AllBeyondTwelveLowWidth192AtTheActualCriticalGridDec27\nimport U5Low192Low28StripSourceSameDec27\nopen RectangularH3 RectangularH3.Backwards107 RectangularH3.Backwards107.YearEnd\nopen RectangularH3.EarlyTransport46 RectangularH3.PaperPencil\nnamespace RectangularH3.V24Central\nvariable {a b c : ℕ}\n'
(w/'SlimFifthLowWide192OriginalBodyDec27.lean').write_text(hdr+s)
print('Original two-owner stage / lower192 offset 13..51 branch / whole lower192 terminal.')
