from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"half-billion-and-middle-strips"))
from actual_witnesses import cert
for a,b,c in [(5,32,89),(5,34,94),(6,34,123),(6,36,129),(5,30,82),(5,35,95),(6,32,114)]:
 s=7400000+100000*a+100*b+c
 result=cert(a,b,c,s)
 assert result[0], (a,b,c,result)
 print(a,b,c,s,result)
