from pathlib import Path
import json, sys
d=Path(__file__).parent
data=json.loads(Path(sys.argv[1]).read_text())
N=data['Ntop']+[[int(i==j) for j in range(7)] for i in range(7)]
word=hex(sum(x<<(10*i) for i,x in enumerate(x for row in N for x in row)))
T=(d/'D8W0ActualBank1331.template').read_text().replace('@word@',word)
(d/'D8W0ActualBank1331.lean').write_text(T)
