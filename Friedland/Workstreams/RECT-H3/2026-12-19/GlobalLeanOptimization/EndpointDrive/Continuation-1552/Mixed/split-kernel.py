from pathlib import Path
import sys,re
p=Path(sys.argv[1]);s=p.read_text()
s,n=re.subn(r'theorem packedD0 : ∀ (\(r : Fin \d+\) \(b : Fin \d+\)),(.*?)^  decide \+kernel',r'theorem packedD0 \1 :\2  fin_cases r <;> fin_cases b <;> decide +kernel',s,flags=re.M|re.S)
assert n==1
p.write_text(s)
