from pathlib import Path
import sys
n=sys.argv.pop(1)
s=Path('emit_split.py').read_text().replace('MidSplitData.lean','MidSplitData'+n+'.lean').replace('for a,vals in [(0,','for a,vals in [('+n+',')
exec(s)
