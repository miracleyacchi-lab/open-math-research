from pathlib import Path as P
import re
w=P(__file__).resolve().parent;o=w.parent/'source38/PaperPackage38'
def typ(s,n):
 a=re.search('theorem '+n+r'\b(.*?)\s*:=\s*by',s,re.S).group(1);return ''.join(a.split())
x=typ((o/'V24Degree.lean').read_text(),'sharpA13');y=typ((w/'cached-physical/package/providers/V24FourData.lean').read_text(),'sharpA13Copy');assert x==y
(w/'pair-sharpA13-type-equivalence.txt').write_text(x+'\n=\n'+y+'\n')
base='U5Low192Low28PairSourceSameDec27';m='U5ActualLow192PairGridWithTheVerifiedOriginalSharpPriceDec27';old=w/(base+'.lean');s=old.read_text();assert s.count('(sharpA13 ha)')==1;s=s.replace('(sharpA13 ha)','(sharpA13Copy ha)');(w/(m+'.lean')).write_text(s)
p=w/'U5AllBeyondTwelveLowWidth192AtTheActualCriticalGridDec27.lean';assert not (w/(p.stem+'.strict.time')).exists();s=p.read_text().replace('import '+base,'import '+m);p.write_text(s)
s=(w/'run-independent-two-owner.py').read_text().replace(base,m);(w/'run-verified-same-price.py').write_text(s)
