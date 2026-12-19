"""Generate compact widths; never regenerate a passed width or the 2606 receipts."""
from pathlib import Path
import argparse
p=argparse.ArgumentParser()
p.add_argument('destination',type=Path)
p.add_argument('--block',type=int,default=4)
p.add_argument('--a-min',type=int,default=25)
p.add_argument('--a-max',type=int,default=47)
args=p.parse_args()
assert args.block>0 and 25<=args.a_min<=args.a_max<=47
old={(25,76),(25,77),(25,99),(31,55),(36,102),(42,139),(47,187)}
old.update((25,b) for b in range(25,45))
print('CenteredGroupedWidthRange')
for a in range(args.a_min,args.a_max+1):
    b=a
    while b<4*a:
        if (a,b) in old:
            b+=1
            continue
        n=1
        while n<args.block and b+n<4*a and (a,b+n) not in old:
            n+=1
        name=f'CenteredGroupA{a:02}B{b:03}N{n:02}'
        (args.destination/(name+'.lean')).write_text(f'''import CenteredGroupedWidthRange

namespace RectangularH3.Centered.ResidueGridAudit
set_option maxRecDepth 25000
set_option maxHeartbeats 24000000
theorem group_{a}_{b}_{n}_ok : checkGroupedRange {a} {b} {n}=true := by decide +kernel
#print axioms group_{a}_{b}_{n}_ok
end RectangularH3.Centered.ResidueGridAudit
''')
        print(name)
        b+=n
